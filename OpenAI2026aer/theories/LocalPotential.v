(** OpenAI (2026), Lemma 2.4. One constant in each positive
    dimension and one centre for the two conclusions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLebesgueDimensions.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialKernels
  PotentialGradient PotentialProfile PotentialDensity PotentialEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalPotential.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation signed := (aer_signed_measure R m).

(** Source for [aer_lemma_2_4]: blueprint lt:potential,
    eq:lt:gradient-equation, eq:lt:weak-one and eq:lt:distribution-control.
    Extend the measures by zero and test the equation in the
    open ball of radius four. The bound M for the test and its
    coordinate derivatives suffices in the second conclusion. *)
Theorem aer_lemma_2_4 :
  (0 < m)%N ->
  exists D : R, 0 < D /\
    forall (v : signed) (F : 'I_m -> 'I_m -> signed) (g : 'I_m -> signed) (eps : R),
      aer_gradient_equation v F g -> aer_gradient_cost F g <= eps ->
      exists c : R,
        (forall t : R, 0 < t ->
          (vol [set x : X | (N x < 2)%R /\ (t < `|aer_signed_density v x - c|)%R]
            <= (D * eps / t)%:E)%E) /\
        forall (f : V -> R) (u : 'I_m -> V -> R) (s M : R),
          s < 2 -> aer_bounded_test f u s M ->
          `|aer_act v f - c * aer_integral_value vol f| <= D * eps * M.
Proof.
move=> mp.
have [G [A [eta [a [Z [kernel radial]]]]]] := aer_radial_kernel_exists R mp.
exact (aer_estimate_from_kernel kernel mp radial).
Qed.
End LocalPotential.
