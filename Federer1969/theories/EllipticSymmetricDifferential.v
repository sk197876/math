(** Federer (1969), 5.2.1, pp. 532–533. The differential
    of a class-p Euclidean map takes values in the space of
    symmetric forms with the inner product of 1.10.6. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness
  NormRegularity NormClassHigherUP NormHigherDifferentialUP
  NormHigherDifferentialSealed NormHigherDifferentialSymmetricForm
  ContinuousMultilinearSealed SymmetricForms SymmetricFormInner
  FiniteCoordinates PartialFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SymmetricDifferential.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation hNX := (inner_norm_real_norm hX).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY hNX hNY).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY hNX hNY).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY hNX hNY).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X Y NX NY hNX hNY).

(** Source for [elliptic_symmetric_differential_space]: Federer
    5.2.1, p. 532, uses the Hilbert topology on the
    symmetric-form space of 1.10.6, p. 49. *)
Definition elliptic_symmetric_differential_space (p : nat) :=
  inner_metric_space
    (symmetric_form_inner_productP hX hY (@coordinate_basisP R m) p).

(** Source for [elliptic_symmetric_differential_field]: Federer
    5.2.1, pp. 532–533. At each point of its open domain, the actual
    class-p differential has a symmetric form representative that
    agrees with the differential on all argument tuples. *)
Theorem elliptic_symmetric_differential_field p (U : set X) (f : X -> Y) :
  norm_class hNX hNY U f p ->
  exists D : X -> elliptic_symmetric_differential_space p,
    forall x, U x -> exists z : Z p,
      partial_function_graph
        (@NormHigherDifferential.value R X Y NX NY hNX hNY Z ev ZN hZ U f p) x z /\
      forall t, D x t = ev p [ffun j => tnth t j] z.
Proof.
move=> [_ [G [hG _]]].
have hGGraph := @NormHigherDifferential.laws R X Y NX NY hNX hNY
  Z ev ZN hZ U f p.
have hChoose x : exists phi : S_m X Y p, U x ->
    forall t, phi t = ev p [ffun j => tnth t j] (G x).
  case: (pselect (U x))=> hx; last by exists 0.
  have [phi [hPhi _]] := @norm_higher_differential_symmetric_form_exists R p X Y
    NX NY hNX hNY Z ev ZN hZ U f x (G x) (hG x hx).
  by exists phi.
have [D hD] := choice hChoose.
exists D=> x hx; exists (G x); split; last exact: hD.
exact: (hGGraph x (G x)).2 (hG x hx).
Qed.
End SymmetricDifferential.
