(** Federer (1969), 4.1.28(3), p. 385:
    the empty unsigned compact source represents zero.
    This endpoint permits an empty or nonconvex target
    without choosing a target point. Its supporting
    ambient map is the constant zero vector, and
    the target-image condition on the source is vacuous. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet LipschitzUP
  LipschitzBasic EuclideanLebesgueDimensions EuclideanCharacteristicCurrent
  MeasureUP CurrentSpaces CurrentOpenRestriction CurrentSupportExtensionality
  CurrentCharacteristicSupportClosure CurrentBoundedCharacteristicFlat
  FlatCurrentsUP FlatCurrentUnion MetricBoundedClosureLaws
  EuclideanCompactLebesgueData CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatPushforwardZero
  UnsignedCurrentChartUP UnsignedCurrentChartAmbient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section UnsignedChartZero.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation MX := (real_norm_metric_space hNX).
Local Notation MY := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Variable U : set Y.
Hypothesis hU : forall y, U y -> norm_domain_interior NY U y.

(** Source for [ambient_unsigned_current_chart_zero]: the
    zero current has the empty exact chart supporting
    condition (3) in 4.1.28, p. 385.
    No positivity of m or nonemptiness of U
    is required for this separate endpoint. *)
Theorem ambient_unsigned_current_chart_zero :
  @is_ambient_unsigned_current_chart R h2 n m U hU 0.
Proof.
pose A := @smooth_compact_empty R X NX hNX FullX.
pose hA := @euclidean_smooth_compact_lebesgue_measurable R m FullX A.
pose Cell := @euclidean_characteristic_current R h2 m (smooth_compact_carrier A) hA.
have hFlat : @is_flat_current R h2 m m FullX hFullX Cell.
  exact: (@current_bounded_characteristic_flat R h2 m
    (smooth_compact_carrier A) hA (@metric_bounded_empty R
      (inner_metric_space (@euclidean_inner_productP R m)))).
have hZero : Cell=0.
  apply: (@current_empty_support_iff_zero R h2 m m FullX hFullX Cell).1.
  have hSupport := @euclidean_characteristic_current_support_closure
    R h2 m (smooth_compact_carrier A) hA.
  change (@current_support R h2 m FullX hFullX m Cell `<=`
    @closure MX set0) in hSupport.
  by rewrite closure0 in hSupport.
pose f := fun _ : X => (0:Y).
have hLip : @is_metric_lipschitz R MX MY FullX f.
  exists 1; split; first exact: ltr01.
  split; first exact: ler01.
  move=> x y _ _.
  change (is_true (NY (0-0)<=1*NX (x-y))).
  rewrite subrr (real_seminorm_zero hNY.1) mul1r.
  exact: real_seminorm_nonnegative hNX.1 _.
have hImage : forall x, smooth_compact_carrier A x -> U (f x).
  by move=> x [].
pose hLocal := @metric_lipschitz_is_local R MX MY FullX f hLip.
pose hFlat0 := @flat_current_zero R h2 m m FullX hFullX.
have hReplace := @current_flat_lipschitz_pushforward_congruence R h2 m n m
  FullX FullY hFullX hFullY f (fun _ _ => Logic.I) hLocal
  Cell 0 hFlat hFlat0 hZero.
have hPush := @current_flat_lipschitz_pushforward_zero R h2 m n m
  FullX FullY hFullX hFullY f (fun _ _ => Logic.I) hLocal hFlat0.
exists A,hA,f,hLip,hImage,hFlat.
pose Restrict := @current_open_restriction R h2 n m U FullY hU hFullY
  (fun _ _ => Logic.I).
have hValue := congr1 (fun Q => Restrict Q) (eq_trans hReplace hPush).
rewrite (lin0 (hom_linear Restrict)) in hValue.
exact: hValue.
Qed.

(** Source for [unsigned_current_chart_zero]: the original
    open-source statement of the empty chart in
    4.1.28(3), p. 385, including m=0. *)
Theorem unsigned_current_chart_zero :
  @is_unsigned_current_chart R h2 n m U hU 0.
Proof.
exact: ambient_unsigned_current_chart_original ambient_unsigned_current_chart_zero.
Qed.
End UnsignedChartZero.
