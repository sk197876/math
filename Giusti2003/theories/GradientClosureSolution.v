(** Giusti (2003), Theorem 10.15, pp. 368–369.
    A bounded load on test gradients has a unique weak solution in
    the Hilbert closure of their range. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology.
From Federer Require Import Hom ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  ScalarNormMetricCompleteness InnerProductUP InnerNorm InnerMetric InnerProductRestriction
  InnerRestrictedNorm HilbertSpaceUP HilbertFormCompactness Bilinear
  BanachDenseLinearExtensionUP BanachDenseLinearExtensionExistence.
From Giusti2003 Require Import CoerciveWeakSolution HilbertGradientClosure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientClosureSolution.
Variables (R : realType) (V E : lmodType R).
Variable B : V -> V -> R.
Hypothesis hB : is_inner_product B.
Variable D : {linear E -> V}.
Local Notation W := (@giusti_gradient_closure R V E B hB D).
Local Notation G := (subspace_space W).
Local Notation hW := (@restricted_inner_productP R V B hB W).
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation NW := (inner_norm hW).
Local Notation S := (real_norm_metric_space hN).
Local Notation inc := (@subspace_val R V W).

Local Definition lift_test (e : E) : G :=
  subspace_lift (@giusti_gradient_closure_test R V E B hB D e).

Local Lemma lift_testE e : inc (lift_test e) = D e.
Proof. exact: subspace_liftE. Qed.

Local Lemma lift_test_linear : linear lift_test.
Proof.
move=> a e f; apply: val_inj.
change (inc (lift_test (a *: e + f)) = inc (a *: lift_test e + lift_test f)).
by rewrite linearP !lift_testE linearP.
Qed.

Definition giusti_gradient_test_lift : Hom E G :=
  @HomMap R E G lift_test (introT (asboolP _) lift_test_linear).

Lemma giusti_gradient_test_liftE e : inc (giusti_gradient_test_lift e) = D e.
Proof. exact: lift_testE. Qed.

Lemma giusti_gradient_test_dense : is_norm_dense_linear_image NW giusti_gradient_test_lift.
Proof.
move=> w eps he.
have hWw := @subspace_valP R V W w.
have hNear : nbhs (inc w : S) [set y : S | mdist (inc w : S) y < eps].
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP (inc w : S) _)).
  by exists eps.
have [y [[e <-] hy]] := hWw _ hNear.
exists e.
rewrite restricted_inner_normE linearB.
change (N (inc w - inc (giusti_gradient_test_lift e)) < eps).
rewrite giusti_gradient_test_liftE.
change (is_true (mdist (inc w : S) (D e : S) < eps)) in hy.
by rewrite real_norm_metric_distanceE in hy.
Qed.

Theorem giusti_10_15_solution_on_gradient_closure (A : G -> G -> R)
    (L : Hom E R^o) (c M C : R) :
  is_hilbert_space hB -> is_symmetric_bilinear A -> 0 < c ->
  (forall v, c * @restricted_inner_product R V B W v v <= A v v <=
    M * @restricted_inner_product R V B W v v) ->
  0 <= C -> (forall e, `|L e| <= C * N (D e)) ->
  exists u : G, (forall e, A u (giusti_gradient_test_lift e) = L e) /\
    c * NW u <= C /\
    forall v : G, (forall e, A v (giusti_gradient_test_lift e) = L e) -> v = u.
Proof.
move=> hV hA hc hBounds hC hL.
have hLen e : NW (giusti_gradient_test_lift e) = N (D e).
  by rewrite restricted_inner_normE giusti_gradient_test_liftE.
have hL' e : `|L e| <= C * NW (giusti_gradient_test_lift e).
  by rewrite hLen; exact: hL.
have [H [hAgree hBound]] := @bounded_dense_linear_extension_exists R E G R^o
  NW (fun t : R^o => `|t|) (inner_norm_real_norm hW) (scalar_absolute_value_norm R)
  (@scalar_norm_metric_complete R) giusti_gradient_test_lift L C hC
  giusti_gradient_test_dense hL'.
have [u [hU [hUE hUnique]]] := @giusti_10_15_coercive_weak_solution
  R G (@restricted_inner_product R V B W) A hW
  (@giusti_gradient_closure_hilbert R V E B hB D hV)
  hA c M hc hBounds (hom_as_linear H) C hC hBound.
have hTest e : A u (giusti_gradient_test_lift e) = L e.
  by rewrite hU hom_as_linearE hAgree.
exists u; split=> //; split=> // v hTestV.
have hVanishing e : A (v-u) (giusti_gradient_test_lift e) = 0.
  by rewrite (bilBl hA.1) hTestV hTest subrr.
have hCauchy (w z : G) : `|A w z| <= Num.max 1 M * (NW w * NW z).
  exact: (@giusti_coercive_pairing_bound R G _ A hW hA c M hc hBounds w z).
have hDens z : A (v-u) z = 0.
  apply/eqP; rewrite -normr_le0; case: (leP `|A (v-u) z| 0)=> // hPos.
  pose K := Num.max 1 M * NW (v-u).
  have hM : 0 <= Num.max 1 M by rewrite le_max ler01.
  have hK : 0 <= K := mulr_ge0 hM (inner_norm_nonnegative hW _).
  have hK1 : 0 < 1 + K by apply: lt_le_trans (ltr01 : (0 : R) < 1) _; rewrite lerDl.
  pose e := `|A (v-u) z| / (1 + K).
  have he : 0 < e by rewrite /e divr_gt0.
  have [w hw] := @giusti_gradient_test_dense z e he.
  have hh := hCauchy (v-u) (z - giusti_gradient_test_lift w).
  rewrite (bilBr hA.1) hVanishing subr0 mulrA -/K in hh.
  have hKstep : K <= 1 + K by rewrite lerDr ler01.
  have h1 := @ler_wpM2r R (NW (z - giusti_gradient_test_lift w))
    (inner_norm_nonnegative hW _) K (1 + K) hKstep.
  have h2 : (1 + K) * NW (z - giusti_gradient_test_lift w) < (1 + K) * e.
    by rewrite (ltr_pM2l hK1).
  have heE : (1 + K) * e = `|A (v-u) z| by rewrite /e mulrCA mulfV ?mulr1 // gt_eqF.
  have hImpossible := le_lt_trans hh (le_lt_trans h1 h2).
  by rewrite heE ltxx in hImpossible.
apply: hUnique=> z.
have hZ := hDens z.
rewrite (bilBl hA.1) (hU z) in hZ.
apply/eqP; by rewrite -subr_eq0 hZ.
Qed.
End GradientClosureSolution.
