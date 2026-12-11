(** Federer (1969), 5.2.15, p. 555, and 4.1.1, p. 346: integration by
    parts in one coordinate direction. Let U be open in R^m, K a compact
    subset of U, b a real function of class 1 on U and phi a real
    function of class 1 on R^m vanishing outside K. The product b phi
    is of class 1 on R^m and vanishes outside K; the integral of its
    partial derivative D_i(b phi) vanishes by 4.1.1, and the product
    rule of 3.1.11, p. 221, gives
      int b D_i phi = - int D_i b phi.
    The integrability of both sides follows from 2.4.10, p. 85: a
    continuous function on U times a continuous function on R^m
    vanishing outside K is continuous on R^m and vanishes outside K. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import Hom InnerProductUP InnerNorm InnerMetric
  InnerNormTopologyAdapters GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext HilbertFormCompactness RealNormUP
  NormMetric NormBoundedLinearTopology NormDifferentialUP NormDifferentialLocal
  NormDifferentialDirectional NormHigherCurveDerivativeUP
  NormDifferentialScalarProduct NormClassOneUP NormRegularity
  NormRegularityOperations NormRegularityLocal NormRegularityBilinear
  NormClassOneDirectionalField NormCompactScalarSummability
  SmoothCompactSet MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic EllipticFiniteTestIntegrals
  CompactScalarDirectionalIntegralZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityByParts.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).

Variables (U K : set X).
Hypothesis hU : forall y, U y -> norm_domain_interior NX U y.
Hypothesis hK : compact [set x : T | K x].
Hypothesis hKU : K `<=` U.

Let hKN : @compact NT K.
Proof.
have h := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
change (@compact NT ((fun x : X => x) @` K)) in h.
by rewrite image_id in h.
Qed.

Let C := @Build_smooth_compact_set R X NX GX setT K (fun _ _ => Logic.I)
  hKN.

Let hKC : forall y, ~ K y -> norm_domain_interior NX (~` K) y.
Proof.
have hClosed : @closed T K := compact_closed (@metric_hausdorff R T) hK.
have hOK : @open NT (~` K) :=
  (@inner_norm_openP R X _ hX (~` K)).1 (closed_openC hClosed).
move=> y hy; apply: (norm_domain_interior_neighbourhood GX (~` K) y).2.
by rewrite openE in hOK; exact: hOK y hy.
Qed.

(** Source for [regularity_zero_extension_class]: Federer 3.1.11,
    p. 220, class k is a local property: a map of class k on U that
    vanishes outside K is of class k on R^m. *)
Lemma regularity_zero_extension_class (h : X -> R^o) (j : nat) :
  norm_class GX GS U h j -> (forall x, ~ K x -> h x = 0) ->
  norm_class GX GS setT h j.
Proof.
move=> hh hOff; apply: norm_class_local_representatives=> x _.
have [hx|hx] := pselect (U x).
  by exists U, h; repeat split=> //.
exists (~` K), (fun _ => 0); split; first by move=> hk; exact: hx (hKU hk).
split=> //; split; first exact: norm_class_constant hKC.
by move=> y hy; rewrite hOff.
Qed.

(** Source for [regularity_product_class]: Federer 3.1.11, p. 221, the
    product of a map of class j on U with a map of class j on R^m
    vanishing outside K is of class j on R^m. *)
Lemma regularity_product_class (b phi : X -> R^o) (j : nat) :
  norm_class GX GS U b j -> norm_class GX GS setT phi j ->
  (forall x, ~ K x -> phi x = 0) ->
  norm_class GX GS setT (fun x => b x * phi x) j.
Proof.
move=> hb hphi hOff; apply: regularity_zero_extension_class.
  apply: (norm_class_scalar_product hb).
  exact: norm_class_open_restriction hphi.
by move=> x hx; rewrite hOff // mulr0.
Qed.

(** Source for [regularity_product_integral]: Federer 2.4.10, p. 85,
    and 2.5.17, p. 111: the product of a continuous function on U with
    a continuous function on R^m vanishing outside K is integrable. *)
Lemma regularity_product_integral (b phi : X -> R^o) :
  norm_class_zero NX NS U b -> norm_class_zero NX NS setT phi ->
  (forall x, ~ K x -> phi x = 0) ->
  exists a : R,
    is_measure_integral mu (real_total_integrand (fun x => b x * phi x))
      a%:E.
Proof.
move=> hb hphi hOff.
have hc := regularity_product_class (j := 0) ((norm_class_zeroP _ _ _ _).2 hb)
  ((norm_class_zeroP _ _ _ _).2 hphi) hOff.
apply: (@norm_compact_scalar_summable R X NX GX mu hm
  (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m) C).
  exact: (norm_class_zeroP _ _ _ _).1 hc.
by move=> x hx; rewrite /= hOff // mulr0.
Qed.

(** Source for [regularity_product_sum_integral]: Federer 2.4.4,
    p. 82, and 2.4.10, p. 85: a finite sum of products of continuous
    functions on U with continuous functions on R^m vanishing outside K
    is integrable. *)
Lemma regularity_product_sum_integral (I : finType) (b phi : I -> X -> R^o) :
  (forall q, norm_class_zero NX NS U (b q)) ->
  (forall q, norm_class_zero NX NS setT (phi q)) ->
  (forall q x, ~ K x -> phi q x = 0) ->
  exists a : R,
    is_measure_integral mu
      (real_total_integrand (fun x => \sum_q b q x * phi q x)) a%:E.
Proof.
move=> hb hphi hOff.
have hex q : exists a : R, is_measure_integral mu
    (real_total_integrand (fun x => b q x * phi q x)) a%:E.
  exact: regularity_product_integral (hb q) (hphi q) (hOff q).
have [a ha] := choice hex.
exists (\sum_q a q).
exact: (elliptic_finite_test_integrals_sum hm
  (f := fun q x => b q x * phi q x) ha).
Qed.

(** Source for [regularity_by_parts]: Federer 4.1.1, p. 346, and the
    product rule of 3.1.11, p. 221: int b D_i phi = - int D_i b phi. *)
Lemma regularity_by_parts (b phi : X -> R^o) (Lb Lphi : X -> Hom X R^o)
    (i : 'I_m) :
  is_norm_class_one_field NX NS U b Lb ->
  is_norm_class_one_field NX NS setT phi Lphi ->
  (forall x, ~ K x -> phi x = 0) ->
  exists a : R,
    is_measure_integral mu
      (real_total_integrand (fun x => b x * Lphi x (e i))) a%:E /\
    is_measure_integral mu
      (real_total_integrand (fun x => Lb x (e i) * phi x)) (- a)%:E.
Proof.
move=> hb hphi hOff.
have hLphi0 x : ~ K x -> Lphi x = 0.
  apply: (@norm_differential_zero_off_compact R X R^o NX NS GX GS C phi
    Lphi hOff)=> y.
  exact: @norm_class_one_differential _ _ _ _ _ _ _ _ hphi y Logic.I.
have hLphiK x : ~ K x -> Lphi x (e i) = 0.
  by move=> hx; rewrite hLphi0 // hom_zeroE.
have hhK x : ~ K x -> b x * phi x = 0 by move=> hx; rewrite hOff // mulr0.
have [a ha] := regularity_product_integral (norm_class_one_zero hb)
  (norm_class_one_directional_continuous GX GS (e i) hphi) hLphiK.
have [c hc] := regularity_product_integral
  (norm_class_one_directional_continuous GX GS (e i) hb)
  (norm_class_one_zero hphi) hOff.
have hb1 : norm_class GX GS U b 1 by apply/norm_class_firstP; exists Lb.
have hphi1 : norm_class GX GS setT phi 1.
  by apply/norm_class_firstP; exists Lphi.
have [Dh hDh] := (norm_class_firstP _ _ _ _).1
  (regularity_product_class hb1 hphi1 hOff).
have hZero := @compact_scalar_directional_integral_zero R X NX GX m e
  (@coordinate_basisP R m) mu hm (@euclidean_distribution_measure_borel R m)
  (@euclidean_distribution_measure_compact_finite R m)
  (@euclidean_distribution_measure_translation R m) C _ Dh (e i) hDh hhK.
have hDhE x : Dh x (e i) = b x * Lphi x (e i) + Lb x (e i) * phi x.
  have hDx := @norm_class_one_differential _ _ _ _ _ _ _ _ hDh x Logic.I.
  have [hx|hx] := pselect (U x); last first.
    have hKx : ~ K x by move=> hk; exact: hx (hKU hk).
    have hDh0 := @norm_differential_zero_off_compact R X R^o NX NS GX GS C
      _ Dh hhK
      (fun y => @norm_class_one_differential _ _ _ _ _ _ _ _ hDh y Logic.I)
      x hKx.
    by rewrite hDh0 hLphi0 // hOff // !hom_zeroE !mulr0 addr0.
  have hphiU := norm_differential_restrict (fun _ _ => Logic.I) (hU hx)
    (@norm_class_one_differential _ _ _ _ _ _ _ _ hphi x Logic.I).
  have hProd := norm_differential_scalar_product GX GS
    (@norm_class_one_differential _ _ _ _ _ _ _ _ hb x hx) hphiU.
  have hDU := norm_differential_restrict (fun _ _ => Logic.I) (hU hx) hDx.
  rewrite (norm_differential_unique GX GS hDU hProd).
  rewrite /scalar_vector_product_linear_term hom_addE hom_scaleE hom_compE.
  by rewrite /= addrC.
have hSum := real_total_integral_add hm ha hc.
have he : (fun x => b x * Lphi x (e i) + Lb x (e i) * phi x) =
    (fun x => Dh x (e i)) by apply: funext=> x; rewrite hDhE.
rewrite he in hSum.
have hac := measure_integral_unique hSum hZero.
have hca : c = - a.
  by apply/eqP; rewrite -addr_eq0 addrC; apply/eqP; case: hac.
by exists a; split=> //; rewrite -hca.
Qed.
End RegularityByParts.
