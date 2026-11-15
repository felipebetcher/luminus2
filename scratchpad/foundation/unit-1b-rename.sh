#!/bin/sh
# Unit 1b: the renames of the attributes (language/syntax.md, Attributes).
# Run from the root of the repository; safe to run twice.
#
#   inline              -> inline(always)
#   noinline            -> inline(never)
#   cold                -> rarely_called
#   tagged(W)           -> tag(W)
#   unfold_closed       -> unfolds_only_when_closed
#   reaches(binder)     -> depth(binder)
#   polarity(T = strict) -> polarity(T = contained), Polarity::Strict -> Polarity::Contained
#
# Only the text inside `#[...]` of a program is changed, so a name of the
# program that is spelled the same stays. A bare `inline` on a line that
# expects LUS1015 is a test that `inline` takes an argument, and stays.
set -eu
cd "$(git rev-parse --show-toplevel)"

git ls-files -z -- '*.lus' | xargs -0 perl -pi -e '
    my $refused = /\/\/~ ERROR LUS1015/;
    s{#\[([^\]]*)\]}{
        my $list = $1;
        $list =~ s/\bnoinline\b/inline(never)/g;
        $list =~ s/\binline\b(?!\s*\()/inline(always)/g unless $refused;
        $list =~ s/\bcold\b/rarely_called/g;
        $list =~ s/\btagged\s*\(/tag(/g;
        $list =~ s/\bunfold_closed\b/unfolds_only_when_closed/g;
        $list =~ s/\breaches\s*\(/depth(/g;
        $list =~ s/(polarity\s*\([^)]*?=\s*)strict\b/${1}contained/g while $list =~ /polarity\s*\([^)]*?=\s*strict\b/;
        "#[$list]"
    }ge;
'

git ls-files -z -- '*.rs' | xargs -0 perl -pi -e 's/\bPolarity::Strict\b/Polarity::Contained/g'

perl -pi -e 's/^(\| `[^`]*` \| `[^`]*` \| )strict( \|)/${1}contained${2}/' model/README.md
