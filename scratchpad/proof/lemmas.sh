#!/bin/sh
# Lists the lemmas of the model, one per line: file:line name, binders and
# statement. Every .v at the root and under fixpoint/ is read as text,
# built or not. Each word given narrows the list to the lemmas that have it,
# case ignored, in the file's name, the lemma's name or its statement:
#   sh lemmas.sh            all of them
#   sh lemmas.sh last app   those that name or state both `last` and `app`
# Lemma, Theorem, Corollary, Proposition, Fact and Remark are listed. A
# lemma in a Section is shown as written, without the Section's variables.
cd "$(dirname "$0")" || exit 1
{ ls ./*.v; find fixpoint -name '*.v' | sort; } | perl -e '
  my @words = map { lc } @ARGV;
  my @files = map { chomp; s{^\./}{}; $_ } <STDIN>;
  my $kind = qr/(?:Lemma|Theorem|Corollary|Proposition|Fact|Remark)/;
  my $attr = qr/(?:(?:Local|Global|\#\[[^\]]*\])[ \t]+)*/;
  for my $file (@files) {
    open my $fh, "<", $file or next;
    local $/;
    my $text = <$fh>;
    close $fh;
    # Comments nest. They are blanked, their line breaks kept, so that the
    # line numbers stay.
    my ($code, $depth) = ("", 0);
    for my $piece (split /(\(\*|\*\))/, $text) {
      if ($piece eq "(*") { $depth++; next }
      if ($piece eq "*)" && $depth > 0) { $depth--; next }
      $piece =~ s/[^\n]//g if $depth > 0;
      $code .= $piece;
    }
    # A statement ends at the first full stop that is followed by space.
    while ($code =~ /^[ \t]*$attr$kind\s+([\w\x27]+)(.*?)\.(?=\s|\z)/gms) {
      my ($name, $rest, $start) = ($1, $2, $-[0]);
      my $line = 1 + substr($code, 0, $start) =~ tr/\n//;
      $rest =~ s/\s+/ /g;
      my $entry = "$file:$line $name$rest";
      my $haystack = lc $entry;
      next if grep { index($haystack, $_) < 0 } @words;
      print "$entry\n";
    }
  }
' -- "$@"
