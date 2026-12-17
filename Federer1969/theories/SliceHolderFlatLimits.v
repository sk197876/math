(** Federer (1969), 4.3.10, p. 448: apply the flat
    seminorm bound to every test form before passing
    to the defining radial limits. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal lra.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentPointEvaluation CurrentFlatNorm CurrentFlatDualSeminormBasic
  CurrentFlatFormSeminormLaws MapSliceLimitExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceHolderFlatLimits.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N k : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation C := (@current_space R h2 N U hU k).
Local Notation DT := (@current_test_space R h2 N U hU k).
Local Notation E := (@current_value R h2 N U hU k).
Local Notation F := (@current_flat_norm R h2 N k U hU K).
Local Notation Q := (@current_flat_test_seminorm R h2 N k U hU K).
Local Notation hQ := (@current_flat_test_is_seminorm R h2 N k U hU K).

(** Source for [slice_holder_flat_test_bound]: the dual
    description in Federer 4.1.12, p. 367, for transferring
    the ball estimate of 4.3.10, p. 448, to the actual test. *)
Lemma slice_holder_flat_test_bound (T : C) (a : R) (phi : DT) :
  (F T <= a%:E)%E -> `|E T phi| <= a * Q phi.
Proof.
move=> hA.
have [b [_ hb]] := @current_flat_dual_finite_value R h2 N k U hU K (E T)
  (le_lt_trans hA (ltry a)).
have hba : b <= a by move: hA; rewrite /current_flat_norm hb lee_fin.
exact: (le_trans (@current_flat_dual_finite_bound R h2 N k U hU K (E T) b hb phi)
  (ler_wpM2r (real_seminorm_nonnegative hQ phi) hba)).
Qed.

(** Source for [slice_holder_flat_radial_bound]: the limit
    inference in Federer 4.3.10, p. 448, by the test
    supremum of 4.1.12, p. 367. *)
Lemma slice_holder_flat_radial_bound (u v : R -> C) (A B : C) (c d : R) :
  0 <= c -> 0 < d ->
  (forall phi, map_slice_radial_limit (fun rho => E (u rho) phi) (E A phi)) ->
  (forall phi, map_slice_radial_limit (fun rho => E (v rho) phi) (E B phi)) ->
  (forall rho, 0 < rho -> rho < d -> (F (u rho-v rho) <= c%:E)%E) ->
  (F (A-B) <= c%:E)%E.
Proof.
move=> hc hd hu hv hUV.
apply: (@current_flat_dual_upper_from_bound R h2 N k U hU K (E (A-B)) c hc)=> phi.
have hEval (T S : C) : E (T-S) phi = E T phi-E S phi.
  change (@current_point_evaluation R h2 N k U hU phi (T-S) =
    @current_point_evaluation R h2 N k U hU phi T -
    @current_point_evaluation R h2 N k U hU phi S).
  exact: linearB.
apply/ler_addgt0Pr=> eps he.
have he2 : 0 < eps/2 by rewrite divr_gt0 // ltr0n.
have [s [hs hS]] := hu phi _ he2.
have [t [ht hT]] := hv phi _ he2.
pose rho := Num.min d (Num.min s t)/2.
have hm : 0 < Num.min d (Num.min s t) by rewrite !lt_min hd hs ht.
have hr : 0 < rho by rewrite /rho divr_gt0 // ltr0n.
have hrm : rho < Num.min d (Num.min s t).
  by rewrite /rho ltr_pdivrMr ?ltr0n // ltr_pMr // ltr1n.
move: hrm; rewrite !lt_min=> /andP [hrd /andP [hrs hrt]].
have hDiff := slice_holder_flat_test_bound phi (hUV rho hr hrd).
have h1 := hS rho hr hrs.
have h2' := hT rho hr hrt.
rewrite (hEval (u rho) (v rho)) in hDiff.
rewrite (hEval A B).
have -> : E A phi-E B phi =
    (E (u rho) phi-E (v rho) phi)-(E (u rho) phi-E A phi)+(E (v rho) phi-E B phi)
  by lra.
apply: le_trans (ler_normD _ _) _.
apply: le_trans (lerD (ler_normB _ _) (lexx _)) _.
lra.
Qed.
End SliceHolderFlatLimits.
