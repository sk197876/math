(** Federer (1969), 4.1.28(3), p. 385:
    an ambient Lipschitz representative on R^m gives
    the original chart on a neighbourhood of its
    compact source. Only the compact image must lie
    in U. Restriction to its open preimage uses
    the earlier original source and target naturality. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import CurrentApproximationOpenRestriction
  Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormBoundedLinearTopology NormOpenPreimage
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic OpenLocalLipschitzCompact SmoothCompactSet
  CurrentSpaces CurrentOpenRestriction CurrentCharacteristicSupportClosure
  EuclideanCharacteristicCurrent OpenEuclideanCharacteristicCurrent
  EuclideanLebesgueDimensions MeasureUP FlatCurrentsUP
  CurrentFlatSupportNeighbourhoodRestriction CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzProofIndependence
  CurrentFlatLipschitzSourceNeighbourhood CurrentFlatLipschitzTargetNeighbourhood
  UnsignedCurrentChartUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AmbientUnsignedChart.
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
Local Notation Restrict := (@current_open_restriction R h2 n m
  U FullY hU hFullY (fun _ _ => Logic.I)).
Local Notation Cell B hB := (@euclidean_characteristic_current R h2 m B hB).
Local Notation C := (@current_space R h2 n U hU m).

(** Source for [is_ambient_unsigned_current_chart]: supporting
    globally extended chart data for 4.1.28(3),
    p. 385. The image condition is only on
    the compact A; no ambient image condition in
    a nonconvex U is imposed. This independent property
    does not select a current or a map. *)
Definition is_ambient_unsigned_current_chart (T : C) : Prop :=
  exists A : smooth_compact_set hNX FullX,
  exists hA : measure_measurable (@euclidean_lebesgue_measure R m)
    (smooth_compact_carrier A),
  exists f : X -> Y,
  exists hLip : @is_metric_lipschitz R MX MY FullX f,
  exists hImage : forall x, smooth_compact_carrier A x -> U (f x),
  exists hFlat : @is_flat_current R h2 m m FullX hFullX
    (Cell (smooth_compact_carrier A) hA),
    Restrict (@CurrentFlatLipschitzPushforward.value R h2 m n m
      FullX FullY hFullX hFullY f (fun _ _ => Logic.I)
      (@metric_lipschitz_is_local R MX MY FullX f hLip)
      (Cell (smooth_compact_carrier A) hA) hFlat)=T.

(** Source for [ambient_unsigned_current_chart_congruence]:
    exact equality of the original target currents
    preserves supporting chart data for 4.1.28,
    p. 385, independently of all image evidence. *)
Lemma ambient_unsigned_current_chart_congruence (T S : C) :
  T=S -> is_ambient_unsigned_current_chart T -> is_ambient_unsigned_current_chart S.
Proof. by move=> <-. Qed.

(** Source for [ambient_unsigned_current_chart_original]: the
    globally extended supporting chart yields precisely
    the original open-source chart of 4.1.28(3),
    p. 385. The same compact A is retained.
    Flatness of its open copy is derived, without
    asserting flat membership indexed by its support. *)
Theorem ambient_unsigned_current_chart_original (T : C) :
  is_ambient_unsigned_current_chart T ->
  @is_unsigned_current_chart R h2 n m U hU T.
Proof.
move=> [A [hA [f [hLip [hImage [hFlat hValue]]]]]].
pose hLocal := @metric_lipschitz_is_local R MX MY FullX f hLip.
pose Z : set X := [set x | FullX x /\ U (f x)].
have hUOpen : @open MY U.
  rewrite openE=> y hy.
  exact: (@norm_domain_interior_neighbourhood R Y NY hNY U y).1 (@hU y hy).
have hClass := @norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY
  FullX f hFullX hLocal.
have hZOpen : @open MX Z :=
  @norm_class_zero_open_preimage R X Y NX NY hNX hNY FullX U f hClass hUOpen.
have hZ : forall x, Z x -> norm_domain_interior NX Z x.
  move=> x hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX Z x).2.
  exact: open_nbhs_nbhs (conj hZOpen hx).
have hAZ : smooth_compact_carrier A `<=` Z.
  move=> x hx; exact: conj Logic.I (@hImage x hx).
pose AZ := @Build_smooth_compact_set R X NX hNX Z
  (smooth_compact_carrier A) hAZ (smooth_compact_is_compact A).
have hClosedA : @closed MX (smooth_compact_carrier A).
  exact: compact_closed (@metric_hausdorff R MX) (smooth_compact_is_compact A).
have hSupportA : @current_support R h2 m FullX hFullX m
    (Cell (smooth_compact_carrier A) hA) `<=` smooth_compact_carrier A.
  have hSupport := @euclidean_characteristic_current_support_closure
    R h2 m (smooth_compact_carrier A) hA.
  by rewrite -((@closure_id MX (smooth_compact_carrier A)).1 hClosedA) in hSupport.
have hSupportZ : @current_support R h2 m FullX hFullX m
    (Cell (smooth_compact_carrier A) hA) `<=` Z.
  exact: subset_trans hSupportA hAZ.
pose hZFull := fun (x : X) (_ : Z x) => Logic.I.
pose S := @open_euclidean_characteristic_current R h2 m Z hZ
  (smooth_compact_carrier A) hA.
have hS : @is_flat_current R h2 m m Z hZ S.
  exact: (@flat_current_support_neighbourhood_restriction R h2 m m
    FullX Z hFullX hZ hZFull (Cell (smooth_compact_carrier A) hA)
    hFlat hSupportZ).1.
pose hLocalZ := @metric_local_lipschitz_domain_restriction R MX MY
  FullX Z f hZFull hLocal.
pose hImageZ := fun (x : X) (hx : Z x) => hx.2.
have hSource := @current_flat_lipschitz_pushforward_open_restriction
  R h2 m n m FullX Z FullY hFullX hZ hFullY hZFull f
  (fun _ _ => Logic.I) hLocal (Cell (smooth_compact_carrier A) hA)
  hFlat hSupportZ hS.
have hTarget := @current_flat_lipschitz_target_neighbourhood_restriction
  R h2 m n m Z U FullY hZ hU hFullY f hImageZ
  (fun _ _ => Logic.I) (fun _ _ => Logic.I) hLocalZ S hS.
have hLipZ : @is_metric_lipschitz R MX MY Z f.
  have [L [hL hBound]] := hLip.
  exists L; split; first exact: hL.
  exact: (@metric_lipschitz_bound_restrict R MX MY FullX Z f L hZFull hBound).
pose hLocalLipZ := @metric_lipschitz_is_local R MX MY Z f hLipZ.
have hData := @current_flat_lipschitz_pushforward_data_independent R h2 m n m
  Z U hZ hU f hImageZ hImageZ hLocalZ hLocalLipZ S hS hS.
exists Z,hZ,AZ,hA,f,hImageZ,hLipZ,hS.
apply: (eq_trans (esym hData)).
apply: (eq_trans (esym hTarget)).
apply: (eq_trans (congr1 (fun Q => Restrict Q) (esym hSource))).
exact: hValue.
Qed.
End AmbientUnsignedChart.
