(** Federer (1969), 4.1.28, p. 386:
    a compact injective integer-density chart gives
    an original rectifiable current on U. Choose
    a source neighbourhood mapping into the prescribed
    compact target neighbourhood, then use the exact
    original source and target pushforward laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import CurrentApproximationOpenRestriction CurrentDomain NormOpenDomainLaws
  Hom RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology NormClassZeroTopology NormOpenPreimage
  OpenLocalLipschitzCompact InnerNorm InnerMetric HilbertFormCompactness
  HomeomorphismUP InnerOwnNormTopology GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanLinearMaps ExteriorGrading ExteriorNorm CurrentCoefficientNorms
  CurrentSpaces CurrentSupportGeometry CurrentOpenRestriction SmoothCompactSet
  SmoothCompactNeighbourhoods CompactSummableMultivectors CompactSummableMultivectorDensity
  CompactSummableMultivectorAmbient CompactSummableMultivectorSupport
  CompactSummableFullCurrentAction CurrentLipschitzLebesgueActionDensity
  CurrentFlatLipschitzPushforwardSealed CurrentLipschitzCompactImage
  CurrentLipschitzAmbientExtensionImage FlatCurrentsUP LipschitzUP LipschitzBasic
  CurrentOpenTotalDensityArithmetic CurrentIntegerTopDensityRectifiable
  RectifiableChartDensityUP RectifiableChartDensityInteger RectifiableCompactChartsUP
  RectifiableCompactChartLaws RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentPushforward RectifiableCompactIndexIncrease
  EuclideanLebesgueDimensions HausdorffMeasure MeasureUP MeasureAlmostUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section IntegerChartImage.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m n : nat.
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
Local Notation hX := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Variable lambda : R.
Variable W : set Y.
Variable C : set X.
Variable f : X -> Y.
Variable xi : Y -> exterior_power Y m.
Variable b : R.
Variable zeta : @compact_summable_multivector_space R h2 m m FullX hX.
Hypothesis hChart : is_uniform_compact_rectifiable_chart lambda C f.
Hypothesis hZeta : @is_rectifiable_chart_density R h2 m n lambda W C f xi b zeta.
Hypothesis hCW : f @` C `<=` W.
Hypothesis hInteger : measure_almost_everywhere_on (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R n)) m) W
  [set y | exists q : nat, exterior_norm (euclidean_two_nonzero R)
    (@euclidean_inner_productP R n) (xi y)=q%:R].
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 m m FullX hX zeta).
Local Notation S := (@compact_summable_multivector_current R h2 m m FullX hX zeta).
Local Notation hS := (@current_lipschitz_lebesgue_action_density_flat R h2 m m FullX hX zeta).
Local Notation hGlobal := (metric_lipschitz_of_bound (rectifiable_chart_global_bound hChart)).
Local Notation hFullLocal := (@metric_lipschitz_is_local R MX MY FullX f hGlobal).
Local Notation hFullImage := (fun (x : X) (_ : True) => Logic.I).
Local Notation Q := (@CurrentFlatLipschitzPushforward.value R h2 m n m
  FullX FullY hX hY f hFullImage hFullLocal S hS).
Variable U : set Y.
Hypothesis hU : forall y, U y -> norm_domain_interior NY U y.
Variable K : smooth_compact_set hNY U.
Hypothesis hNeighbourhood : forall y, (f @` C) y -> @nbhs _ MY y (smooth_compact_carrier K).

(** Source for [rectifiable_integer_chart_image_original_open]: each
    actual integer chart current is rectifiable in
    the same prescribed compact target neighbourhood,
    4.1.28, p. 386. No bound on
    its signed integer multiplicity is imposed. *)
Theorem rectifiable_integer_chart_image_original_open :
  @is_rectifiable_current_supported_in R h2 n m U hU K
    (@current_open_restriction R h2 n m U FullY hU hY (fun _ _ => Logic.I) Q).
Proof.
pose Inner : set Y := @interior MY (smooth_compact_carrier K).
pose Z := [set x | FullX x /\ Inner (f x)].
have hClass := @norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY
  FullX f hX hFullLocal.
have hOpenZ : @open MX Z := @norm_class_zero_open_preimage R X Y NX NY hNX hNY
  FullX Inner f hClass (@open_interior MY (smooth_compact_carrier K)).
have hZ : forall x, Z x -> norm_domain_interior NX Z x.
  move=> x hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX Z x).2.
  exact: open_nbhs_nbhs (conj hOpenZ hx).
have hCZ : C `<=` Z.
  move=> x hx; split; first exact: Logic.I.
  apply: (@hNeighbourhood (f x)); by exists x.
have hCompactC : @compact MX C.
  have hMove := continuous_compact
    (continuous_subspaceT (homeomorphism_continuous
      (inner_own_norm_homeomorphism (@euclidean_inner_productP R m))))
    (rectifiable_chart_compact hChart).
  by rewrite image_id in hMove.
pose CZ := @Build_smooth_compact_set R X NX hNX Z C hCZ hCompactC.
pose CFull := @Build_smooth_compact_set R X NX hNX FullX C (fun _ _ => Logic.I) hCompactC.
have [L hCL] := @smooth_compact_neighbourhood_exists R X NX hNX m
  (@coordinate_basis R m) (@coordinate_basisP R m) Z hZ CZ.
pose RZ := @current_open_restriction R h2 m m Z FullX hZ hX (fun _ _ => Logic.I).
have hRZAction := @current_open_total_density_restriction R h2 m m Z hZ
  (@euclidean_lebesgue_measure R m) raw S (@compact_summable_full_current_action R h2 m m zeta).
have hIntegerSource := @rectifiable_chart_density_integer_almost R h2 m n lambda W C f xi b
  zeta hChart hCW hZeta hInteger.
have hSourceRect := @current_integer_top_density_rectifiable R h2 m Z hZ CZ L hCL raw (RZ S)
  (@compact_summable_multivector_size R h2 m m FullX hX zeta)
  (rectifiable_chart_density_outside hZeta)
  (@compact_summable_top_scalar_measurable R h2 m zeta)
  (@compact_summable_multivector_ambient_integral R h2 m m FullX hX zeta)
  hIntegerSource hRZAction.
pose hRestricted : @is_flat_current R h2 m m Z hZ (RZ S) :=
  ex_intro _ L (@rectifiable_current_flat_supported R h2 m m Z hZ L (RZ S) hSourceRect).
have hImage : forall x, Z x -> U (f x).
  move=> x hx; exact (@smooth_compact_in_domain R Y NY hNY U K (f x)
    (@interior_subset MY (smooth_compact_carrier K) (f x) hx.2)).
have hLocal := @metric_local_lipschitz_domain_restriction R MX MY FullX Z f
  (fun _ _ => Logic.I) hFullLocal.
have hSupportS : @current_support R h2 m FullX hX m S `<=` Z.
  have hRawOff : forall x : current_domain R m FullX,
      ~smooth_compact_carrier CFull (set_val x) ->
      @compact_summable_multivector_value R h2 m m FullX hX zeta x=0.
    move=> x hx; rewrite -(@compact_summable_multivector_ambient_inside R h2 m m FullX hX zeta x).
    exact (@rectifiable_chart_density_outside R h2 m n lambda W C f xi b zeta hZeta
      (set_val x) hx).
  exact: subset_trans (@compact_summable_multivector_current_support R h2 m m FullX hX
    zeta CFull hRawOff) hCZ.
have hNatural := @current_lipschitz_ambient_extension_image R h2 m n m Z U hZ hU f f
  hImage hLocal hGlobal (fun _ _ => erefl _) S hS hSupportS hRestricted.
have hImageRect := @rectifiable_current_lipschitz_pushforward R h2 m n m Z U hZ hU
  f hImage hLocal L (RZ S) hRestricted hSourceRect.
have hImageK : smooth_compact_carrier
    (@current_lipschitz_compact_image R m n Z U hZ f hImage hLocal L) `<=`
    smooth_compact_carrier K.
  change (f @` smooth_compact_carrier L `<=` smooth_compact_carrier K).
  move=> y [x hx <-].
  have hInZ : Z x := @smooth_compact_in_domain R X NX hNX Z L x hx.
  exact (@interior_subset MY (smooth_compact_carrier K) (f x) hInZ.2).
rewrite hNatural.
exact: rectifiable_compact_index_increase hImageK hImageRect.
Qed.
End IntegerChartImage.
