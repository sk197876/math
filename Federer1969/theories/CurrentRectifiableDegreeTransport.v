(** Equal natural degree indices for the compact-density action in
    Federer (1969), 4.1.30, p. 387, used in the time slices
    of 4.3.18, p. 459. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorHomogeneousProducts SmoothCompactSet CurrentSpaces CurrentDegreeTransport
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentRectifiableDegreeTransport.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation C j := (@current_space R h2 n U hU j).
Local Notation Field j K := (@is_current_rectifiable_field R h2 n j U K).
Local Notation Src j := (@is_current_rectifiable_source R h2 n j U hU).

Lemma current_rectifiable_field_degree_transport j k (e : j=k)
    (K : smooth_compact_set hN U) (xi : X -> exterior_power X j) :
  Field j K xi -> Field k K (fun x => exterior_reindex e (xi x)).
Proof. by case: k / e. Qed.

Lemma current_rectifiable_source_degree_transport j k (e : j=k)
    (xi : X -> exterior_power X j) (S : C j) :
  Src j xi S -> Src k (fun x => exterior_reindex e (xi x))
    (@current_degree_transport R h2 n U hU j k e S).
Proof. by case: k / e. Qed.
End CurrentRectifiableDegreeTransport.
