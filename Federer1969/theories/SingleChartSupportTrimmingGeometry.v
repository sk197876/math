(** Federer (1969), 4.1.28, p. 385:
    A intersect f-inverse(spt T) is an actual
    compact parameter set. Every original interior
    compact K gives the open source f-inverse(IntK)
    used for the subsequent rectangles. The support
    compactness follows from that original K; it is
    not an extra mass, flatness or normality premise. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import NormClassOneUP
  RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology NormOpenDomainLaws NormClassZeroTopology
  NormClassHigherRestriction NormOpenPreimage OpenLocalLipschitzCompact
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic SmoothCompactSet CurrentSpaces CurrentSupportGeometry
  EuclideanLebesgueDimensions MeasureUP EuclideanCompactLebesgueData.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [single_chart_support_trimming_geometry]:
    the exact compact source and original open
    neighbourhood required by the proof of (3)
    implies (2) in 4.1.28, p. 385.
    No closure replaces the actual trimmed set.
    Empty supports and zero-dimensional sources remain included. *)
Theorem single_chart_support_trimming_geometry
    (R : realType) (h2 : (1+1:R)!=0) m n
    (Z : set (R_n R m)) (U : set (R_n R n))
    (hZ : forall x, Z x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R m)) Z x)
    (hU : forall y, U y -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U y)
    (A : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R m)) Z)
    (g : R_n R m -> R_n R n)
    (hGlobal : @is_metric_lipschitz R
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m)))
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))) setT g)
    (K : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (T : @current_space R h2 n U hU m)
    (hInterior : forall y, @current_support R h2 n U hU m T y ->
      norm_domain_interior (inner_norm (@euclidean_inner_productP R n))
        (smooth_compact_carrier K) y) :
  exists B : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U,
    smooth_compact_carrier B=@current_support R h2 n U hU m T /\
  exists W : set (R_n R m),
  exists hW : forall x, W x -> norm_domain_interior
    (inner_norm (@euclidean_inner_productP R m)) W x,
  exists C : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R m)) W,
    measure_measurable (@euclidean_lebesgue_measure R m) (smooth_compact_carrier C) /\
    (W `<=` Z) /\
    (forall x, W x -> @interior
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
      (smooth_compact_carrier K) (g x)) /\
    smooth_compact_carrier C=[set x | smooth_compact_carrier A x /\
      @current_support R h2 n U hU m T (g x)].
Proof.
pose X := R_n R m.
pose Y := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R m).
pose NY := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R m).
pose hNY := inner_norm_real_norm (@euclidean_inner_productP R n).
pose MX := real_norm_metric_space hNX.
pose MY := real_norm_metric_space hNY.
pose Full := fun _ : X => True.
pose hFull := fun (x : X) (_ : True) => norm_full_domain_interior NX x.
pose Support := @current_support R h2 n U hU m T.
have hSupportK : Support `<=` smooth_compact_carrier K.
  move=> y hy; apply: (@norm_domain_interior_member R Y NY hNY (smooth_compact_carrier K) y).
  exact: (@hInterior y hy).
have hSupportU : Support `<=` U := subset_trans hSupportK (smooth_compact_in_domain K).
have hSupportCompact := @current_support_compact_bound R h2 n m U hU K T hSupportK.
pose B := @Build_smooth_compact_set R Y NY hNY U Support hSupportU hSupportCompact.
have hClosedB : @closed MY Support := compact_closed (@metric_hausdorff R MY) hSupportCompact.
pose hLocal := @metric_lipschitz_is_local R MX MY Full g hGlobal.
have hClass := @norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY
  Full g hFull hLocal.
have hContinuous : continuous (fun x : MX => (g x : MY)).
  move=> x; exact: (@norm_class_zero_continuous_at R X Y NX NY hNX hNY
    Full g x hClass Logic.I).
have hPreimageClosed : @closed MX [set x | Support (g x)] :=
  (@continuous_closedP MX MY g).1 hContinuous Support hClosedB.
pose Carrier := smooth_compact_carrier A `&` [set x | Support (g x)].
have hCarrierClosed : @closed MX Carrier.
  exact: closedI (compact_closed (@metric_hausdorff R MX) (smooth_compact_is_compact A)) hPreimageClosed.
have hCarrierCompact : @compact MX Carrier.
  exact: subclosed_compact hCarrierClosed (smooth_compact_is_compact A) (fun x hx => hx.1).
pose Inner : set Y := @interior MY (smooth_compact_carrier K).
pose W := [set x | Z x /\ Inner (g x)].
have hClassZ : norm_class_zero NX NY Z g :=
  @norm_class_zero_open_restriction R X Y NX NY Full Z g
    (fun _ _ => Logic.I) hZ hClass.
have hWOpen : @open MX W := @norm_class_zero_open_preimage R X Y NX NY hNX hNY
  Z Inner g hClassZ (@open_interior MY (smooth_compact_carrier K)).
have hW : forall x, W x -> norm_domain_interior NX W x.
  move=> x hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).2.
  exact: open_nbhs_nbhs (conj hWOpen hx).
have hCarrierW : Carrier `<=` W.
  move=> x [hxA hxS]; split; first exact: smooth_compact_in_domain A x hxA.
  exact: (@norm_domain_interior_neighbourhood R Y NY hNY (smooth_compact_carrier K)
    (g x)).1 (@hInterior (g x) hxS).
pose C := @Build_smooth_compact_set R X NX hNX W Carrier hCarrierW hCarrierCompact.
exists B; split; first reflexivity.
exists W,hW,C; split.
- exact: (@euclidean_smooth_compact_lebesgue_measurable R m W C).
- split; first by move=> x hx; exact: hx.1.
  split; first by move=> x hx; exact: hx.2.
  reflexivity.
Qed.
