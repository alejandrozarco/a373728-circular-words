"""check_words.py WORD... : direct definition check. A cyclic word is good if every permutation of its letters is a subsequence of some rotation read once."""
import sys
from itertools import permutations
def sub(p,r):
    it=iter(r); return all(x in it for x in p)
def missing(w):
    A=sorted(set(w)); R=[w[i:]+w[:i] for i in range(len(w))]; return [''.join(p) for p in permutations(A) if not any(sub(p,r) for r in R)]
for w in sys.argv[1:]:
    m=missing(w); print(w,"letters",len(set(w)),"length",len(w),"GOOD: all permutations found" if not m else f"BAD: {len(m)} missing, e.g. {m[0]}")
