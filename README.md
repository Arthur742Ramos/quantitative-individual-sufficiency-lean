# Quantitative individual sufficiency and Bayes correlated equilibrium

Suppose two finite information structures $S$ and $T$ share a prior on the payoff state. Payoffs lie in $[0,1]$. A player can respond to their own signal and their own recommended action.

- $R(S,T)$ is the worst cost of reproducing a Bayes correlated equilibrium outcome from $S$ under $T$. For each finite game and source equilibrium outcome, the cost is the least possible maximum ex-ante gain from a unilateral deviation among rules that reproduce the joint state–action law exactly.
- $\delta(S,T)$ uses one coupling of the two structures. For each player, compare their posterior on the state and opponents’ original signals before and after additionally observing their target signal. Take the expected total variation, then the maximum over players, then the minimum over couplings.
- $\eta(S,T)$ minimizes the maximum individual total variation between the coupled law of $(\theta,s,t_i)$ and the source law of $(\theta,s)$ followed by a private kernel $g_i(t_i\mid s_i)$. All players share one coupling, and each private kernel is optimized separately.

Lean proves $R=\eta$ and $\delta/2\le R\le\delta$, with both constants sharp. A finite game and source equilibrium outcome attain the worst cost, and a target rule attains the fixed-outcome minimum. For three structures with the same prior, $R(S,U)\le R(S,T)+R(T,U)$. These results are available through `import QIS`.

For two or more players, `QIS.exact_polynomial_attainment` constructs an attaining game with exactly $|S_i|q^3|T_i|$ actions for player $i$. Here $q$ is the least power of two covering 2 and every source and target signal alphabet size. Each player holds one other player's affine verification seed. The proof gives an obedient source rule, a target rule with regret exactly $R$, and a private deviation with gain at least $R$ under every exact reproduction.

## Reproduce the checks

From the repository root, use the pinned Lean toolchain and Mathlib dependencies. The first command builds the library with warnings treated as errors. The second compiles a client that imports its public entry point. The axiom audit checks the declarations reachable from the public import. The Python commands check the 18 stored LP certificates and enumerate an affine witness over fields of order two and four using exact arithmetic.

```sh
lake --wfail build
lake env lean -DwarningAsError=true scripts/Public.lean
lake env lean -DwarningAsError=true scripts/ProofIntegrity.lean
python3 -S computation/finite_lp.py --verify computation/certificates.json
python3 -S computation/affine_witness.py
```
