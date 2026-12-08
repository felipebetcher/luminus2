"""SQLite in WAL mode shared by several processes, as a store of blocks
would be: each process reads the values of a run, then writes those it
made, one transaction a module.

Usage: python3 -I sqlite_processes.py FOLDER

FOLDER is made and holds the database; remove it after. For 1, 4 and 8
processes at once, each does ROUNDS modules: READS point reads by a key
of 32 bytes, then one transaction of WRITES values of SIZE bytes. Prints
the wall time, the time the processes spent in their transactions (most
of it waiting for the lock of the writer), and the size of the log.
"""
import multiprocessing as mp
import os
import random
import sqlite3
import sys
import time

ROUNDS = 50
READS = 200
WRITES = 20
SIZE = 5400  # a record of a block of the library, as measured before


def connect(path):
    connection = sqlite3.connect(path, timeout=30, isolation_level=None)
    connection.execute("pragma journal_mode=wal")
    connection.execute("pragma synchronous=normal")
    return connection


def worker(path, seed, out):
    random.seed(seed)
    connection = connect(path)
    in_writes = 0.0
    reads = 0.0
    for round_ in range(ROUNDS):
        start = time.perf_counter()
        for _ in range(READS):
            key = random.randbytes(32)
            connection.execute("select bytes from value where key = ?", (key,)).fetchone()
        reads += time.perf_counter() - start
        start = time.perf_counter()
        connection.execute("begin immediate")
        for _ in range(WRITES):
            connection.execute(
                "insert or ignore into value (key, bytes) values (?, ?)",
                (random.randbytes(32), random.randbytes(SIZE)),
            )
        connection.execute("commit")
        in_writes += time.perf_counter() - start
    out.put((reads, in_writes))


def main():
    folder = sys.argv[1]
    os.makedirs(folder, exist_ok=True)
    for processes in (1, 4, 8):
        path = os.path.join(folder, f"store-{processes}.sqlite")
        connection = connect(path)
        connection.execute(
            "create table if not exists value (key blob primary key, bytes blob not null) without rowid"
        )
        connection.close()
        out = mp.Queue()
        start = time.perf_counter()
        jobs = [mp.Process(target=worker, args=(path, seed, out)) for seed in range(processes)]
        for job in jobs:
            job.start()
        results = [out.get() for _ in jobs]
        for job in jobs:
            job.join()
        wall = time.perf_counter() - start
        reads = sum(r for r, _ in results)
        writes = sum(w for _, w in results)
        wal = os.path.getsize(path + "-wal") if os.path.exists(path + "-wal") else 0
        n_reads = processes * ROUNDS * READS
        n_writes = processes * ROUNDS * WRITES
        print(
            f"{processes} processes: wall {wall:.2f} s; {n_reads} reads, {reads / n_reads * 1e6:.1f} us each; "
            f"{processes * ROUNDS} transactions of {WRITES} values, {writes:.2f} s in them summed "
            f"({writes / (processes * ROUNDS) * 1e3:.1f} ms each); "
            f"database {os.path.getsize(path) / 1e6:.1f} MB, log {wal / 1e6:.1f} MB"
        )


if __name__ == "__main__":
    main()
