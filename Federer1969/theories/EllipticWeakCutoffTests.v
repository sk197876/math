(** Federer (1969), 5.2.3, p. 536: the cutoff tests
    phi f and phi² f have compact support in U and class one.
    Their actual gradients have the required product expansions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology ring.
From Federer Require Import Hom RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct EuclideanHomInnerCharts InnerMetric InnerNorm HilbertFormCompactness
  NormRegularity NormRegularityOperations NormRegularityBilinear NormRegularityLocal
  NormClassOneUP NormClassOneDirectionalField NormDifferentialUP NormDifferentialLocal
  NormDifferentialScalarProduct NormHigherCurveDerivativeUP NormOpenDomainLaws
  EuclideanDistributionMeasureContext CurrentMapDifferential CurrentClassOneCompactPlateau
  CompactSupportFunctionUP SmoothCompactSet EllipticCutoffDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section WeakCutoffTests.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun r : R^o => `|r|).
Local Notation T := (real_norm_metric_space GX).
Variable U : set X.
Variable f : X -> Y.
Variable phi : X -> R^o.
Local Notation F := (fun x => phi x *: f x).
Local Notation G := (fun x => phi x ^+ 2 *: f x).
Local Notation K := (@real_function_support R T phi).
Local Notation D := (@current_map_differential R m k U).

(** Source for [elliptic_weak_cutoff_tests]: the cutoff and
    product-rule bounds on Federer 5.2.3, p. 536. The
    derivative of the cutoff is zero outside its support. *)
Theorem elliptic_weak_cutoff_tests (L : R) :
  norm_class GX GY U f 1%N ->
  norm_class_all_orders GX GR setT phi ->
  @compact T K -> K `<=` U -> 0 <= L ->
  (forall x (P : Hom X R^o), has_norm_differential NX NR setT phi x P ->
    forall v, `|P v| <= L * NX v) ->
  exists (C : smooth_compact_set GX U) (P : X -> H),
    smooth_compact_carrier C = K /\
    norm_class GX GY U F 1%N /\ norm_class GX GY U G 1%N /\
    (forall x, ~ K x -> F x = 0 /\ G x = 0 /\ P x = 0) /\
    (forall x, NH (P x) <= L * NY (f x)) /\
    forall x, U x ->
      D F x = P x + phi x *: D f x /\
      D G x = (2 * phi x) *: P x + (phi x ^+ 2) *: D f x.
Proof.
move=> hf hPhi hK hKU hL hSlope.
have hf1 := (@norm_class_firstP R X Y NX NY GX GY U f).1 hf.
have hU x (hx : U x) :=
  (@norm_class_continuous R X Y NX NY GX GY U f 1%N hf x hx).1.
have hPhiU := @norm_class_open_restriction R X R^o NX NR GX GR setT U
  phi 1%N (fun _ _=> Logic.I) hU (hPhi 1%N).
have hF := norm_class_scalar_product hPhiU hf.
have hSq : (fun x => phi x ^+ 2) = (fun x => phi x *: phi x).
  by apply: funext=> x; rewrite expr2.
have hPhiSq : norm_class GX GR U (fun x => phi x ^+ 2) 1%N.
  rewrite hSq; exact (norm_class_scalar_product hPhiU hPhiU).
have hG : norm_class GX GY U G 1%N := norm_class_scalar_product hPhiSq hf.
have hPhi1 := (@norm_class_firstP R X R^o NX NR GX GR setT phi).1 (hPhi 1%N).
have [J hJ] := hPhi1.
pose P x := hom_comp (scalar_coefficient_linear_map (f x)) (J x).
pose C := @Build_smooth_compact_set R X NX GX U K hKU hK.
exists C,P; split; first by [].
split; first exact: hF.
split; first exact: hG.
have hJd x := @norm_class_one_differential R X R^o NX NR setT phi J hJ x Logic.I.
pose C0 := @Build_smooth_compact_set R X NX GX setT K (fun _ _=>Logic.I) hK.
have hOff x : ~ K x -> phi x=0 := @real_function_zero_off_support R T phi x.
split.
- move=> x hx.
  have hPhi0 := hOff x hx.
  have hJ0 := @norm_differential_zero_off_compact R X R^o NX NR GX GR
    C0 phi J hOff hJd x hx.
  split; first by rewrite hPhi0 scale0r.
  split; first by rewrite hPhi0 expr0n // scale0r.
  apply: hom_ext=> v; rewrite /P hJ0 hom_compE !hom_zeroE.
  change (0 *: f x = 0); exact: scale0r.
split.
- move=> x; apply: elliptic_cutoff_rank_one_bound hL _.
  exact: hSlope x (J x) (hJd x).
move=> x hx.
have hJU := @norm_differential_restrict R X R^o NX NR setT U phi x (J x)
  (fun _ _=>Logic.I) (hU x hx) (hJd x).
have hDf := @current_class_one_map_differential_actual R m k U f hf1 x hx.
exact: (@elliptic_two_cutoff_differentials R m k U phi f x (J x) (D f x) hJU hDf).
Qed.
End WeakCutoffTests.
