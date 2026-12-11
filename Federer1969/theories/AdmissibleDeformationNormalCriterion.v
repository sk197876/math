(** Federer (1969), 4.1.7, p. 358, used in 4.2.2, p. 398 ("we note
    that f_{#u}T is in N_m(R^k) and H_u(f,g)T is in N_{m+1}(R^k)"):
    a flat current of finite mass whose boundary, in positive degree,
    has finite mass is normal. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentBoundary CurrentIntegrationCriterion CurrentMassSealed
  CurrentFiniteMassRepresentation CurrentSupportGeometry NormalCurrentsUP
  FlatCurrentsUP FlatCurrentFinite.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleNormalCriterion.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable k : nat.
Local Notation Y := (R_n R k).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Variable V : set Y.
Hypothesis hV : forall y, V y -> norm_domain_interior NY V y.
Local Notation C := (fun p => @current_space R h2 k V hV p).
Local Notation M := (fun p => @CurrentMass.value R h2 k p V hV).

(** Source for [admissible_flat_normal_zero]: a flat current of degree
    zero with finite mass is normal, Federer 4.1.7, p. 358. *)
Lemma admissible_flat_normal_zero (S : C 0%N) :
  @is_flat_current R h2 k 0%N V hV S -> (M 0%N S < +oo)%E ->
  @is_normal_current R h2 k V hV 0%N S.
Proof.
move=> [K hK] hM; split.
  by split=> //; exact: current_finite_mass_representation.
apply: (@current_support_compact_bound R h2 k 0%N V hV K).
exact: flat_current_supported_support hK.
Qed.

(** Source for [admissible_flat_normal_succ]: a flat current of
    positive degree with finite mass and finite boundary mass is normal,
    Federer 4.1.7, p. 358. *)
Lemma admissible_flat_normal_succ j (S : C j.+1) :
  @is_flat_current R h2 k j.+1 V hV S -> (M j.+1 S < +oo)%E ->
  (M j (@current_boundary R h2 k j V hV S) < +oo)%E ->
  @is_normal_current R h2 k V hV j.+1 S.
Proof.
move=> [K hK] hM hBM; split.
  split; first exact: current_finite_mass_representation.
  exact: current_finite_mass_representation.
apply: (@current_support_compact_bound R h2 k j.+1 V hV K).
exact: flat_current_supported_support hK.
Qed.
End AdmissibleNormalCriterion.
