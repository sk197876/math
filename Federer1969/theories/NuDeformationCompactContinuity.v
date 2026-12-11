(** Federer (1969), 4.2.26, pp. 424 and 431. Each finite
    cubical cut with positive weight transports a Cauchy
    sequence in the flat size modulo nu. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet CurrentSpaces IntegralCurrentClassesUP
  IntegralCurrentAlgebra IntegralCurrentNegate
  AdmissibleDeformationUP CubicalRetraction CubicalRetractionSymmetry
  EuclideanClosedSupportTube DeformationTheoremAdmissible
  DeformationTheoremWeight
  FlatChainsModNuSize NuDeformationCompactImages NuDeformationOrdinaryLinear
  NuDeformationCompactStepFlat NuDeformationCompactPushFlat
  NuDeformationLimitFlat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuDeformationCompactContinuity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Variable K L : smooth_compact_set hNX Full.
Variables nu p : nat.
Local Notation C m := (@current_space R h2 n Full hFull m).
Local Notation intIn m := (@is_integral_current_supported_in R h2 n Full
  hFull m K).
Local Notation Fnu J m := (@nu_flat_size R h2 n Full hFull J nu m).
Local Notation Cauchy J m := (@nu_deformation_cauchy R h2 n Full hFull nu J m).
Variable Y : nat -> C p.
Hypothesis hY : forall i, intIn p (Y i).
Hypothesis hYC : Cauchy K p Y.

(** Source for [nu_deformation_compact_operator_cauchy]:
    the compact flat-size inequalities of Federer 4.2.26,
    p. 424 preserve Cauchy sequences, for the finite cuts
    in the deformation on p. 431. *)
Local Lemma nu_deformation_compact_operator_cauchy q (F : C p -> C q) c :
  0 < c ->
  (forall i j, F (Y i - Y j) = F (Y i) - F (Y j)) ->
  (forall Z, intIn p Z -> (Fnu L q (F Z) <= c%:E * Fnu K p Z)%E) ->
  Cauchy L q (fun k => F (Y k)).
Proof.
move=> hc hSub hBound e he.
have hc0 : (0 <= c%:E)%E by rewrite lee_fin ltW.
have heta : 0 < (e / 2) / c by rewrite !divr_gt0 ?ltr0n.
have [N hN] := @hYC _ heta.
exists N=> i j hi hj /=.
rewrite -hSub.
have hD : intIn p (Y i - Y j).
  exact: integral_current_add_supported (hY i)
    (integral_current_negate_supported (hY j)).
apply: le_lt_trans (hBound _ hD) _.
apply: le_lt_trans (lee_wpmul2l hc0 (ltW (hN i j hi hj))) _.
rewrite -EFinM lte_fin mulrC divfK ?gt_eqF //.
by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
Qed.

Hypothesis hn : (0 < n)%N.
Variable a : X.
Hypothesis ha : @cubical_unit_cube R n a.
Variables k i : nat.
Hypothesis hk : (k <= n)%N.
Hypothesis hki : (k <= i)%N.
Hypothesis hi : (i <= n)%N.
Variable c : R.
Hypothesis hc : 0 < c.
Hypothesis hCut : forall x, smooth_compact_carrier K x ->
  c <= @cubical_retraction_weight R n k (x + a).
Hypothesis hL : forall x,
  @euclidean_closed_support_tube R n (smooth_compact_carrier K) (2 * n%:R) x ->
  norm_domain_interior NX (smooth_compact_carrier L) x.
Local Notation push := (@deformation_push R h2 n k i a p).
Local Notation step := (@deformation_step R h2 n k i a p).
Local Notation cp q := ((n%:R ^+ q * c^-1 ^+ q)%R : R).
Local Notation ch q := ((n%:R ^+ q.+1 * c^-1 ^+ q)%R : R).

(** Source for [nu_deformation_compact_cut_operators_cauchy]:
    on compact positive-weight cuts the affine maps and
    affine homotopies of 4.2.2, p. 397 preserve Cauchy
    sequences for the modular deformation on p. 431. *)
Lemma nu_deformation_compact_cut_operators_cauchy :
  Cauchy L p (fun l => push (Y l)) /\ Cauchy L p.+1 (fun l => step (Y l)).
Proof.
have hAdj l := @nu_deformation_compact_admissible R h2 n hn K a
  k c hc hCut p (Y l) (hY l).
have hD l l' : intIn p ((-1) *: Y l' + Y l).
  by rewrite scaleN1r; exact: integral_current_add_supported
    (integral_current_negate_supported (hY l')) (hY l).
have hSub l l' : Y l - Y l' = (-1) *: Y l' + Y l by rewrite scaleN1r addrC.
have hAdD l l' := @nu_deformation_compact_admissible R h2 n hn K a
  k c hc hCut p _ (hD l l').
have hnR : 0 <= (n%:R : R) by exact: ler0n.
have hcR : 0 <= c^-1 by rewrite invr_ge0 ltW.
have hCp q : 0 <= cp q := mulr_ge0 (exprn_ge0 _ hnR) (exprn_ge0 _ hcR).
have hCh q : 0 <= ch q := mulr_ge0 (exprn_ge0 _ hnR) (exprn_ge0 _ hcR).
split.
- apply: (nu_deformation_compact_operator_cauchy
    (c := (1 + cp p + cp p.+1))) => [|l l'|Z hZ].
  + by rewrite !ltr_wpDr // ltr01.
  + rewrite hSub (@nu_deformation_push_linear R h2 n hn k i a p (-1)
      (Y l') (Y l) hk hki (leqW hi) (hAdj l') (hAdj l) (hAdD l l')).
    by rewrite scaleN1r addrC.
  exact: (@nu_deformation_compact_push_flat_bound R h2 n hn K L a
    ha k i hk hki (leqW hi) c hc hCut hL nu p Z hZ).
apply: (nu_deformation_compact_operator_cauchy
  (c := (1 + ch p + cp p.+1 + cp p.+1 + ch p.+1))) => [|l l'|Z hZ].
- by rewrite !ltr_wpDr // ltr01.
- rewrite hSub (@nu_deformation_step_linear R h2 n hn k i a p (-1)
    (Y l') (Y l) hk hki hi (hAdj l') (hAdj l) (hAdD l l')).
  by rewrite scaleN1r addrC.
exact: (@nu_deformation_compact_step_flat_bound R h2 n hn K L a
  ha k i hk hki hi c hc hCut hL nu p Z hZ).
Qed.
End NuDeformationCompactContinuity.
