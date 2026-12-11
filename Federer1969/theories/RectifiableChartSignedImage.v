(** Federer (1969), 4.1.28, p. 386. For the compact univalent
    chart of the unit-density special case, the oriented Hausdorff
    current equals the difference of the positive and negative
    characteristic images. Use 4.1.25 on each actual fibre and
    compare its differential plane with the tangent to B. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP NormDifferentialDirectional
  NormOpenDomainLaws InnerNorm InnerMetric InnerNormInequalities HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct EuclideanLinearMaps
  InnerExterior InnerExteriorPositivity ExteriorGrading ExteriorNorm AssociatedSubspace
  EuclideanDifferentialOrientation EuclideanDifferentialOrientationContinuity
  RectifiableChartPullbackAlgebra RectifiableChartDifferentialSigns
  UnivalentCharacteristicImageDensity CurrentAreaRegularFibreTangents
  FiniteMeasurableTangentRestriction EuclideanClosedSupportTubeNorm
  PositiveJacobianImageNull BorelAreaSelection InjectiveDifferentialPieceUP
  HausdorffMeasure HausdorffClosedCoverAgreement EuclideanLebesgueDimensions
  CurrentDomain CurrentSpaces CurrentDensityAction CurrentOpenRestriction
  CurrentOpenTotalDensityArithmetic CurrentFlatLipschitzPushforwardSealed
  EuclideanCharacteristicCurrent CurrentBoundedCharacteristicFlat
  AlternatingPairing SmoothCompactSet EuclideanCompactLebesgueData
  CharacteristicFunctionUP CharacteristicFunctionSealed LipschitzUP LipschitzBasic
  MetricLipschitzCompactImage MetricBoundedClosureLaws CoveringFamilyUP
  TopologicalBorel BorelRegularMeasureUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureApproximateTangentUP MeasureRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  SummableRealFunctionUP MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SignedImage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables m n : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation MX := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation MY := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hX := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation V := (exterior_power Y m).
Local Notation hE := (@exterior_inner_productP R (euclidean_two_nonzero R) Y
  (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m).
Local Notation EI := (inner_metric_space hE).
Local Notation EN := (exterior_norm (euclidean_two_nonzero R) (@euclidean_inner_productP R n)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation H := (@hausdorff_measure R MY m).
Variables (B : set Y) (C : set X) (f : X -> Y) (xi : Y -> V).
Hypothesis hC : @compact (real_norm_metric_space hNX) C.
Hypothesis hLip : @is_metric_lipschitz R MX MY setT f.
Hypothesis hInj : forall x z, C x -> C z -> f x = f z -> x = z.
Hypothesis hCB : f @` C `<=` B.
Hypothesis hB : measure_measurable H B.
Hypothesis hFinite : (H B < +oo)%E.
Hypothesis hXi : is_measure_measurable_function H (partial_function_total (fun y => (xi y : EI))).
Local Notation Plane A := (measure_approximate_tangent_cone hNY (measure_restrict H A) m).
Hypothesis hGeometry : measure_almost_everywhere_on H B [set y |
  simple (xi y) /\ EN (xi y) = 1 /\ Plane B y = [set v | FedererSimple.T (xi y) v]].
Local Notation sign := (@rectifiable_chart_differential_sign R m n C f xi).
Local Notation hLocal := (@metric_lipschitz_is_local R (real_norm_metric_space hNX)
  (real_norm_metric_space hNY) setT f hLip).
Local Notation push := (@CurrentFlatLipschitzPushforward.value R h2 m n m
  FullX FullY hX hY f (fun _ _ => Logic.I) hLocal).
Let compactC := @Build_smooth_compact_set R X NX hNX FullX C (fun _ _ => Logic.I) hC.
Let measurableC := @euclidean_smooth_compact_lebesgue_measurable R m FullX compactC.
Let boundedC := @euclidean_smooth_compact_bounded R m FullX compactC.
Let hSign (s : R) := @rectifiable_chart_differential_sign_measurable R m n C f xi s
  measurableC hLip hXi.
Let hBound (s : R) : @metric_set_bounded R MX (sign s) :=
  @metric_bounded_subset R MX (sign s) C (fun x h => h.1) boundedC.
(** Source for [rectifiable_chart_sign_image]: one of the two
    actual characteristic pushforwards in 4.1.28, p. 386. *)
Definition rectifiable_chart_sign_image (s : R) :=
  push (@euclidean_characteristic_current R h2 m (sign s) (hSign s))
    (@current_bounded_characteristic_flat R h2 m (sign s) (hSign s) (hBound s)).
Local Notation imageCell := rectifiable_chart_sign_image.
Local Notation cut := (fun y => @CharacteristicFunction.value R Y (f @` C) y *: xi y).

(** Source for [rectifiable_chart_signed_image]: the last equality
    in the proof of (4) implies (3) on p. 386 of 4.1.28.
    The difference of the two genuine pushforwards acts on each
    original test by the Hausdorff integral with density eta on
    the compact image. A critical or undefined differential never
    contributes a signed parameter. *)
Theorem rectifiable_chart_signed_image :
  @is_current_density_action R h2 n m H cut (imageCell 1 - imageCell (-1)).
Proof.
have hH := @hausdorff_measure_is_measure R MY m.
have hCInner : @compact MX C := (@inner_norm_compact_topology_iff R X
  (@euclidean_inner_product R m) (@euclidean_inner_productP R m) C).2 hC.
have hfC : @is_metric_lipschitz R MX MY C f.
  have [l [hl hBounded]] := hLip.
  exists l; split; first exact: hl.
  exact: (@metric_lipschitz_bound_restrict R MX MY setT C f l
    (fun _ _ => Logic.I) hBounded).
have hImageCompact := @metric_lipschitz_compact_image R MX MY C f hCInner hfC.
have hImageMeas := borel_regular_borel_measurable hH
  (@hausdorff_measure_borel_regular R MY m)
  (closed_borel_set (compact_closed (@metric_hausdorff R MY) hImageCompact)).
have hTangent := @finite_measurable_subset_approximate_tangent_equal R m n
  B (f @` C) hB hImageMeas hCB hFinite.
have hPlane := @current_area_regular_fibre_tangents R m n f C hLip hCInner.
have hAway : measure_almost_everywhere H (~` (f @` (~` positive_euclidean_jacobian_locus f))).
  rewrite /measure_almost_everywhere setCK.
  exact: nonpositive_jacobian_image_null hLip.
have hAtGeom := (measure_almost_everywhere_on_implication H B _).1 hGeometry.
have hAtTan := (measure_almost_everywhere_on_implication H (f @` C) _).1 hTangent.
have hInject s : forall x z, sign s x -> sign s z -> f x = f z -> x = z.
  move=> x z hx hz; exact: @hInj x z hx.1 hz.1.
have [wP [hActP hWP]] := @univalent_characteristic_image_density R h2 m n f
  (sign 1) hLip (hInject 1) (hSign 1) (hBound 1).
have [wN [hActN hWN]] := @univalent_characteristic_image_density R h2 m n f
  (sign (-1)) hLip (hInject (-1)) (hSign (-1)) (hBound (-1)).
have hAE := measure_almost_everywhere_and hH hWP
  (measure_almost_everywhere_and hH hWN (measure_almost_everywhere_and hH hAway
    (measure_almost_everywhere_and hH hPlane (measure_almost_everywhere_and hH hAtTan hAtGeom)))).
have hEqual : measure_almost_everywhere H [set y | wP y - wN y = cut y].
  apply: (measure_almost_everywhere_mono hH _ hAE) => y [hp [hn [hNo [hRange [hTan hG]]]]].
  change (wP y - wN y = cut y).
  case: (pselect ((f @` C) y)) => hy.
  - have [a ha hay] := hy.
    have hPos : positive_euclidean_jacobian_locus f a.
      apply: contrapT=> hNot; apply: hNo; by exists a.
    rewrite positive_jacobian_injective_locus in hPos.
    have [D [hd hi]] := hPos.
    have [hSimple [hUnit hAssoc]] := hG (@hCB y hy).
    have hAlign : [set v | FedererSimple.T (xi y) v] = range D.
      by rewrite -hAssoc -(hTan hy); exact: hRange a ha hay D hd hi.
    have hLine : xi y != 0 -> simple (xi y) /\ [set v | FedererSimple.T (xi y) v] = range D.
      by move=> _; split.
    have [hRepr hAbs] := @rectifiable_chart_scalar_reconstruction R m n D (xi y) hi hLine.
    rewrite hUnit in hAbs.
    have hxNZ : xi y != 0.
      by rewrite -(exterior_norm_eq0 (euclidean_two_nonzero R) (@euclidean_inner_productP R n))
        hUnit oner_eq0.
    have hDiff : xi y <> - xi y.
      move=> hNeg.
      have hDouble := congr1 (fun v : V => xi y + v) hNeg.
      change (xi y + xi y = xi y + - xi y) in hDouble.
      rewrite addrN in hDouble.
      have hz : xi y = 0.
        apply: (scalerI h2); by rewrite scaler0 scalerDl !scale1r.
      by rewrite hz eqxx in hxNZ.
    have hMember (s : R) : (f @` sign s) y <->
        euclidean_differential_orientation D = s *: xi y.
      split.
      + move=> [x [hx [D' [hd' [_ hs]]]] hxy].
        have hxa := @hInj x a hx ha (eq_trans hxy (esym hay)).
        subst x.
        have heq := @norm_differential_unique R X Y NX NY hNX hNY setT f a D D' hd hd'.
        by rewrite heq -hay.
      + move=> hs; exists a; last exact: hay.
        split; first exact: ha.
        exists D; split; first exact: hd.
        split; first exact: hi.
        by rewrite hay.
    have hActSide (s : R) : euclidean_differential_orientation D = s *: xi y -> sign s a.
      move=> hs; split; first exact: ha.
      exists D; split; first exact: hd.
        split; first exact: hi.
        by rewrite hay.
    rewrite (characteristic_on_set (@CharacteristicFunction.laws R Y (f @` C)) hy) scale1r.
    case: (leP 0 (rectifiable_chart_scalar_coefficient D (xi y))) => hsg.
    + rewrite (ger0_norm hsg) in hAbs.
      rewrite hAbs scale1r in hRepr.
      have hand : euclidean_differential_orientation D = (1:R) *: xi y.
        by rewrite scale1r hRepr.
      have hOff : ~ (f @` sign (-1)) y.
        move=> h; have wrong := (hMember (-1)).1 h.
        rewrite scaleN1r in wrong; apply: hDiff; exact: eq_trans hRepr wrong.
      by rewrite (hp.2 a (hActSide 1 hand) hay D hd hi) (hn.1 hOff) subr0 hRepr.
    + rewrite (ler0_norm (ltW hsg)) in hAbs.
      have hCoeff := congr1 (fun t : R => -t) hAbs.
      change (- - rectifiable_chart_scalar_coefficient D (xi y) = - (1:R)) in hCoeff.
      rewrite opprK in hCoeff.
      rewrite hCoeff scaleN1r in hRepr.
      have hand : euclidean_differential_orientation D = (-1:R) *: xi y.
        by rewrite scaleN1r hRepr opprK.
      have hOff : ~ (f @` sign 1) y.
        move=> h; have wrong := (hMember 1).1 h.
        rewrite scale1r in wrong; apply: hDiff.
        exact: eq_trans hRepr (congr1 (fun v : V => -v) wrong).
      by rewrite (hp.1 hOff) (hn.2 a (hActSide (-1) hand) hay D hd hi) sub0r hRepr.
  - have hOff (s : R) : ~ (f @` sign s) y.
      move=> [x hx hxy]; apply: hy; by exists x; first exact: hx.1.
    by rewrite (hp.1 (hOff 1)) (hn.1 (hOff (-1))) subrr
      (characteristic_off_set (@CharacteristicFunction.laws R Y (f @` C)) hy) scale0r.
have hSubtract := @current_open_total_density_difference R h2 n m FullY hY H hH
  wP wN (imageCell 1) (imageCell (-1)) hActP hActN.
move=> phi; apply: (measure_integral_almost_equal hH (hSubtract phi)).
apply: (measure_almost_everywhere_mono hH _ hEqual) => y heq.
change (wP y - wN y = cut y) in heq.
exists (pairing (cut y) (@current_test_value R h2 n FullY hY m phi y))%:E.
split; rewrite real_total_integrand_graph //; by rewrite heq.
Qed.
End SignedImage.
