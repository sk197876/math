(** Federer (1969), 4.5.9 (6), pp. 488–489. The scalar cutoffs and
    their products with the height have global Lipschitz bounds for
    the weighted convergence of the graph terms. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring.
From Federer Require Import NormalTopCutoff NormalTopCutoffBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SubgraphCutoffScalarLipschitz.
Variable R : realType.
Local Notation beta := (@normal_top_cutoff R).

(** Source for [subgraph_cutoff_scalar_lipschitz]: the cutoff of
    Federer 4.5.8, p. 481, used in the convergence proof of 4.5.9 (6),
    pp. 488–489. The scalar bump bound of 3.1.13 scales by 1/j.
    Supporting lemma. *)
Lemma subgraph_cutoff_scalar_lipschitz :
  exists L : R, 0 < L /\ forall (j : nat) (r s : R), (0 < j)%N ->
    `|beta j r - beta j s| <= (L / j%:R) * `|r - s|.
Proof.
have [L [hL hBump]] := @normal_top_bump_lipschitz R.
exists L; split=> // j r s hj.
rewrite !normal_top_cutoff_bump.
apply: (le_trans (hBump _ _)).
rewrite -mulrBl normrM normfV (ger0_norm (ler0n _ j)).
by rewrite [X in L * X]mulrC mulrA.
Qed.

(** Source for [subgraph_cutoff_scalar_height_lipschitz]: the factor
    r beta_j(r) in Federer 4.5.9 (6), pp. 488–489. The height term in
    the product estimate is bounded by 2j on the cutoff support,
    which cancels the scale denominator in the cutoff bound.
    Supporting lemma. *)
Lemma subgraph_cutoff_scalar_height_lipschitz :
  exists C : R, 0 < C /\ forall (j : nat) (r s : R), (0 < j)%N ->
    `|beta j r * r - beta j s * s| <= C * `|r - s|.
Proof.
have [L [hL hCutoff]] := subgraph_cutoff_scalar_lipschitz.
pose C := 1 + 2 * L.
have hC : 0 < C by rewrite /C addr_gt0 ?mulr_gt0 ?ltr01 ?ltr0n.
exists C; split=> // j r s hj.
have hjR : 0 < (j%:R : R) by rewrite ltr0n.
have hProduct u v : `|v| <= 2 * j%:R ->
    `|beta j u * u - beta j v * v| <= C * `|u - v|.
  move=> hv.
  have hRange : `|beta j u| <= 1.
    have /andP [h0 h1] := @normal_top_cutoff_range R j u.
    by rewrite (ger0_norm h0).
  have hFirst := @ler_wpM2r R `|u - v| (normr_ge0 _) _ _ hRange.
  rewrite mul1r in hFirst.
  have hSecond : `|beta j u - beta j v| * `|v| <= (2 * L) * `|u - v|.
    apply: (le_trans (ler_pM (normr_ge0 _) (normr_ge0 _)
      (hCutoff j u v hj) hv)).
    have eProduct : ((L / j%:R) * `|u - v|) * (2 * j%:R) =
        ((j%:R)^-1 * j%:R) * ((2 * L) * `|u - v|) by ring.
    by rewrite eProduct (mulVf (lt0r_neq0 hjR)) mul1r.
  have eSplit : beta j u * u - beta j v * v =
      beta j u * (u - v) + (beta j u - beta j v) * v by ring.
  rewrite /C mulrDl mul1r eSplit.
  apply: (le_trans (ler_normD _ _)).
  rewrite !normrM; exact: lerD hFirst hSecond.
case: (leP `|s| (2 * j%:R)) => hs; first exact: hProduct.
case: (leP `|r| (2 * j%:R)) => hr.
- have h := hProduct s r hr.
  by rewrite (distrC (beta j s * s) (beta j r * r)) (distrC s r) in h.
- rewrite (@normal_top_cutoff_outer R j r hj (ltW hr))
    (@normal_top_cutoff_outer R j s hj (ltW hs)) !mul0r subrr normr0.
  exact: mulr_ge0 (ltW hC) (normr_ge0 _).
Qed.

End SubgraphCutoffScalarLipschitz.
