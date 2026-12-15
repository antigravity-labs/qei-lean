# Line 17 (QEI), audit-ext r1 H9: used by check_axioms.sh `coverage`.  Namespace-aware list of the
# fully-qualified names of every declaration (any attribute, private/protected/noncomputable,
# any indentation).  Anonymous instances are printed as ANON_INSTANCE, private ones as PRIVATE:<name>.
# print fully-qualified names of every declaration (namespace-aware); ANON for anonymous instances
my @st;
while (<>) {
  if (/^\s*namespace\s+(\S+)/) { push @st, ['n',$1]; next; }
  if (/^\s*section(?:\s+(\S+))?\s*$/) { push @st, ['s',$1//'']; next; }
  if (/^\s*end(?:\s+(\S+))?\s*$/) { pop @st; next; }
  if (/^\s*(?:@\[[^\]]*\]\s*)?((?:(?:private|protected|noncomputable|nonrec)\s+)*)(?:theorem|lemma|def|structure|abbrev|instance|class|inductive)\s+([^\s:({\[]+)/) {
    my ($mods,$n)=($1,$2); my $p=join('.', map {$_->[1]} grep {$_->[0] eq 'n'} @st);
    print(($mods =~ /private/ ? "PRIVATE:" : "").($p ? "$p.$n" : $n)."\n"); next; }
  if (/^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*instance\s*[:\[{(]/) { print "ANON_INSTANCE\n"; }
}
