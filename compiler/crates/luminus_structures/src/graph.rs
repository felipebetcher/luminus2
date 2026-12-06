//! The strongly connected parts of a graph.
//!
//! Tarjan, "Depth-first search and linear graph algorithms", 1972: one
//! walk, depth first, that gives each node the number it was met at and
//! the lowest number it reaches back to; a node that reaches back no
//! further than itself closes a part. The walk keeps its own stack and
//! none of the thread, since a chain as long as the graph is a valid
//! input.
//!
//! Time: O(nodes + edges). Space: O(nodes).

/// The strongly connected parts of a graph, each after the parts it
/// reaches. `edges[node]` are the nodes that node reaches.
#[must_use]
pub fn strongly_connected(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    // tidy(constant): a mark: a node not visited yet
    const NEW: usize = usize::MAX;
    let count = edges.len();
    let mut number = vec![NEW; count];
    let mut low = vec![0; count];
    let mut on_stack = vec![false; count];
    let mut stack = Vec::new();
    let mut parts = Vec::new();
    let mut next = 0;
    // A node and how many of its edges were followed.
    let mut walk: Vec<(usize, usize)> = Vec::new();
    for root in 0..count {
        if number[root] != NEW {
            continue;
        }
        walk.push((root, 0));
        while let Some(&mut (node, ref mut followed)) = walk.last_mut() {
            if *followed == 0 {
                number[node] = next;
                low[node] = next;
                next += 1;
                stack.push(node);
                on_stack[node] = true;
            }
            if let Some(&to) = edges[node].get(*followed) {
                *followed += 1;
                if number[to] == NEW {
                    walk.push((to, 0));
                } else if on_stack[to] {
                    low[node] = low[node].min(number[to]);
                }
                continue;
            }
            walk.pop();
            if let Some(&(parent, _)) = walk.last() {
                low[parent] = low[parent].min(low[node]);
            }
            if low[node] == number[node] {
                let mut part = Vec::new();
                while let Some(top) = stack.pop() {
                    on_stack[top] = false;
                    part.push(top);
                    if top == node {
                        break;
                    }
                }
                parts.push(part);
            }
        }
    }
    parts
}
