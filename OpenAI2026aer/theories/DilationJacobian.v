(** OpenAI (2026), Lemmas 2.5 and 2.7. Volume of a
    translated and rescaled chart. See blueprint eq:st:scaled-volume. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom NormRegularity NormDifferentialUP
  NormClassOneUP.
From Federer Require Import NormAffineDilationDifferentials NormRegularityOperations
  NormDifferentialChain NormDifferentialLocal NormDifferentialArithmetic
  NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLinearJacobian FiniteCoordinates
  HilbertFormCompactness EuclideanHomOperator InnerNormInequalities.
From Federer Require Import EuclideanOrthonormalJacobian EuclideanStiefelInnerSplitting
  InnerExterior FiniteExteriorPowers ExteriorGrading ExteriorMapScaling
  ExteriorNorm ExteriorOperatorEstimate EuclideanLinearMaps ExteriorMaps.
From OpenAI2026aer Require Import BaseDilation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DilationJacobian.
Variables (R : realType) (m n : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation T := (R_n R m).
Local Notation E := (R_n R n).
Local Notation H := (Hom T E).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Local Notation e := (@coordinate_basis R m).
Variables (a : T) (s : R).
Local Notation F := (aer_base_dilation a s).
Local Notation G := (aer_base_inverse a s).
Hypothesis sp : 0 < s.

(** Source for [aer_dilation_jacobian]: blueprint eq:st:scaled-volume.
    Evaluate the top exterior power on the unit coordinate product. *)
Lemma aer_dilation_jacobian (L : H) :
  Jac (s*:L) = s^+m * Jac L.
Proof.
have orth := @euclidean_coordinate_orthonormal_family R m.
pose w := e_lambda e (ord_tuple m).
have act (A : H) : exterior_power_map (hom_as_linear A) m w =
    e_lambda (fun i => A (e i)) (ord_tuple m).
  by rewrite /w exterior_map_indexed_product.
have hs v : hom_as_linear (s*:L) v = s*:hom_as_linear L v by rewrite !hom_as_linearE hom_scaleE.
rewrite (euclidean_jacobian_orthonormal_frame _ orth)
  (euclidean_jacobian_orthonormal_frame L orth) -!act.
rewrite (@exterior_power_map_scale R T E (hom_as_linear L)
  (hom_as_linear (s*:L)) s hs m w) exterior_norm_scale normrX.
by rewrite (ger0_norm (ltW sp)).
Qed.

Variables (A : set Y) (M : T -> H).
Local Notation B := (F @^-1` A).
Local Notation L := (fun x => s*:M (F x)).
Local Notation J := (fun x => Jac (M x)).
Local Notation J0 := (fun x => (s^+m)^-1 * Jac (L x)).

(** Source for [aer_dilation_density]: blueprint eq:st:scaled-volume.
    The volume factor of the new chart divided by the volume
    scale is the old factor at the corresponding point. *)
Lemma aer_dilation_density : J0 = (fun x => J (F x)).
Proof.
apply: funext=> x; rewrite aer_dilation_jacobian.
by rewrite mulrA mulVf ?gt_eqF ?exprn_gt0 // mul1r.
Qed.
Local Notation abs := (fun z : R^o => `|z|).
Local Notation GA := (scalar_absolute_value_norm R).

(** Source for [aer_dilation_density_differential]: blueprint
    eq:st:scaled-volume. Differentiate after cancelling the
    two volume factors. *)
Lemma aer_dilation_density_differential (x : T) (D : Hom T R^o) :
  has_norm_differential NT abs A J (F x) D ->
  has_norm_differential NT abs B J0 x (s*:D).
Proof.
move=> diff; rewrite aer_dilation_density.
exact (aer_base_preimage_differential GT GA diff).
Qed.

(** Source for [aer_dilation_derivative_class]: blueprint
    st:scaling. The rescaled chart differential is of class one. *)
Lemma aer_dilation_derivative_class :
  norm_class GT GO A M 1%N -> norm_class GT GO B L 1%N.
Proof.
move=> cm; exact (norm_class_scale s (aer_base_preimage_class a s cm)).
Qed.

(** Source for [aer_dilation_second_differential]: blueprint
    eq:st:chart-bound. Both differentiations contribute a factor s. *)
Lemma aer_dilation_second_differential (x : T) (D : Hom T H) :
  has_norm_differential NT ON A M (F x) D ->
  has_norm_differential NT ON B L x (s*:(s*:D)).
Proof.
move=> diff; exact (norm_differential_scale GT GO s
  (aer_base_preimage_differential GT GO diff)).
Qed.
End DilationJacobian.
