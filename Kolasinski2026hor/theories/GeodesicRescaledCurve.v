(** MK2, Corollary 3.15. Rescale the range of the reparametrised
    compact curve and retain its actual first and second derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals topology.
From Federer Require Import TensorUP Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormRegularityOperations NormClassZeroTopology NormDifferentialArithmetic NormHigherCurveDerivativeUP
  RelativeClassUP GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness.
From MK2 Require Import BendingCurves CompactCurveDerivatives BendingParameterChange.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GeodesicRescaledCurve.
Variables (R : realType) (n : nat).
Local Notation X := R^o.
Local Notation NX := (fun x : X => `|x|).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation RX := (real_norm_metric_space hNX).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation D := (@mk2_interval_curve_derivative R n).
Local Notation rel := (@norm_class_relative R X E NX N hNX hN).

Lemma mk2_compact_curve_target_scale (a b : R) (f : X -> E) (s : R) :
  a < b -> rel `[a,b] `[a,b] f 2%N ->
  let F := fun z => s*:f z in rel `[a,b] `[a,b] F 2%N /\
  forall z, (`[a,b] : set X) z ->
  D a b F z=s*:D a b f z /\ D a b (D a b F) z=s*:D a b (D a b f) z.
Proof.
move=> hab hf F.
have hRel : rel `[a,b] `[a,b] F 2%N.
  move=> t ht.
  have [U [G [htU [hG hEq]]]] := hf t ht.
  exists U,(fun z=>s*:G z); split=> //; split; first exact: (@norm_class_scale R X E NX N hNX hN U G s 2%N hG).
  by move=> z hz hzU; split=> //; rewrite /F (hEq z hz hzU).2.
have hDiff (U : set X) (G : X -> E) (z : X) (v : E) :
    has_norm_differential NX N U G z (scalar_coefficient_linear_map v) ->
    has_norm_differential NX N U (fun x=>s*:G x) z (scalar_coefficient_linear_map (s*:v)).
  move=> hDG.
  have h := @norm_differential_scale R X E NX N hNX hN U G z _ s hDG.
  have he : s*:scalar_coefficient_linear_map v=scalar_coefficient_linear_map (s*:v).
    apply: hom_ext=> x; rewrite hom_scaleE.
    change (s*:(x*:v)=x*:(s*:v)).
    by rewrite !scalerA mulrC.
  by rewrite he in h.
split=> // z hz.
have [U [G [hzU [hG hEq]]]] := hf z hz.
have [V [hV hDG]] := mk2_open_curve_class_derivative hG.
have [W [_ hDV]] := mk2_open_curve_class_derivative hV.
have hU : @open RX U := @norm_class_zero_domain_open R X E NX N hNX U G
  (norm_class_continuous hG).
have hFirst x (hx : (`[a,b] : set X) x) (hxU : U x) : D a b f x=V x :=
  @mk2_interval_derivative_from_ambient R n a b x f G U (V x) hab hx hU
    (fun y hy hyU => esym (hEq y hy hyU).2) (hDG x hxU).
have hFirstScale x (hx : (`[a,b] : set X) x) (hxU : U x) : D a b F x=s*:V x :=
  @mk2_interval_derivative_from_ambient R n a b x F (fun y=>s*:G y) U (s*:V x) hab hx hU
    (fun y hy hyU => congr1 (fun v=>s*:v) (esym (hEq y hy hyU).2)) (hDiff U G x (V x) (hDG x hxU)).
have hSecond := @mk2_interval_derivative_from_ambient R n a b z (D a b f) V U (W z)
  hab hz hU (fun x hx hxU => esym (hFirst x hx hxU)) (hDV z hzU).
have hSecondScale := @mk2_interval_derivative_from_ambient R n a b z (D a b F)
  (fun x=>s*:V x) U (s*:W z) hab hz hU
  (fun x hx hxU => esym (hFirstScale x hx hxU)) (hDiff U V z (W z) (hDV z hzU)).
by rewrite (hFirst z hz hzU) (hFirstScale z hz hzU) hSecond hSecondScale.
Qed.
End GeodesicRescaledCurve.
