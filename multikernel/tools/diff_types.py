#!/usr/bin/env python3
"""diff_types.py LOG : for each DIFF block of a #same_type log, show where challenge and delivered types diverge."""
import sys
L=open(sys.argv[1]).read().split("\n")
for i,l in enumerate(L):
    if l.startswith("DIFF"):
        a=L[i+1].split("challenge: ",1)[1]; b=L[i+2].split("delivered: ",1)[1]
        k=next((j for j in range(min(len(a),len(b))) if a[j]!=b[j]),min(len(a),len(b)))
        print(l); print("  challenge …"+a[max(0,k-150):k+250]); print("  delivered …"+b[max(0,k-150):k+250]); print()
