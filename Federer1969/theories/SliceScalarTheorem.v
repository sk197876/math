(** Federer (1969), 4.3.4, pp. 440–441: the centred slice of a
    normal current by a locally Lipschitz scalar function exists
    at every level. Its original flat curve has finite length,
    and is continuous at the levels with zero total variation
    on the fibre. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate CurrentDomain CurrentSpaces CurrentDegreeTransport FunctionalSupportUP
  CurrentBoundary CurrentBoundarySupport CurrentIntegrationCriterion CurrentMassSealed NormalCurrentsUP
  NormalisedCurrentSealed NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  SmoothCompactSet FlatCurrentsUP FlatCurrentFinite FlatCurrentSpaces LipschitzUP LipschitzBasic
  CurrentLipschitzGlobalPlateau MapSliceBallForm MapSliceDefinition MapSliceSmoothLimit
  CurrentApproximationOpenRestriction
  MapSliceLimitExtension CurveVariationUP CurrentSlicesUP MeasureUP MeasureBasic
  SliceScalarTrapezoidBoundary SliceScalarBallTrapezoid SliceScalarBallMean
  SliceScalarReflection SliceScalarLength SliceScalarRelative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceScalarTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R 1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R 1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R 1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation p := (@euclidean_one_project R).
Local Notation e := (@euclidean_one_embed R).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation spt d := (@current_support R h2 n U hU d).
Local Notation TrC a b H := (@current_degree_transport R h2 n U hU a b H).
Local Notation bd := (@current_boundary R h2 n m U hU).
Local Notation val d := (@current_value R h2 n U hU d).
Variable T : C m.+1.
Hypothesis hN : @is_normal_current R h2 n U hU m.+1 T.

(** Source for [slice_scalar_support_index]: the compact index
    K = spt T of Federer 4.3.4, p. 441. *)
Definition slice_scalar_support_index : smooth_compact_set hNX U :=
  @Build_smooth_compact_set R X NX hNX U (spt m.+1 T) (fun _ hx => hx.1) hN.2.

Local Notation K := slice_scalar_support_index.
Local Notation hTK := (fun (x : X) (hx : spt m.+1 T x) => hx).
Local Notation TS := (TrC _ _ (esym (addn1 m)) T).
Local Notation hFlat := (@slice_scalar_original_flat R h2 n m U hU T hN K hTK).
Local Notation hFN := (@flat_current_norm_is_norm R h2 n m U hU K).
Local Notation FM := (real_norm_metric_space hFN).
Local Notation inc := (@flat_current_inclusion R h2 n m U hU K).
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Local Notation u := (fun x : X => p (f x)).
Local Notation Plus r := (@slice_scalar_relative_plus R h2 n m U hU f hf T hN.1.1 hN.1.2 r).
Local Notation Minus r := (@slice_scalar_relative_minus R h2 n m U hU f hf T hN.1.1 hN.1.2 r).
Local Notation muT := (@NormalisedCurrent.measure R h2 n m.+1 U hU T hN.1.1).
Local Notation muB := (@NormalisedCurrent.measure R h2 n m U hU (bd T) hN.1.2).
Local Notation Level r := (@current_slice_level R n U u r).
Local Notation Slice r := (@map_slice R h2 n 1 m U hU f hf TS hFlat (e r)).
Local Notation At r Z := (@is_map_slice_at R h2 n 1 m U hU f hf TS hFlat (e r) Z).

(** Source for [federer_4_3_4]: the assertions of Federer 4.3.4,
    pp. 440–441, for the original locally Lipschitz map and normal
    current. The finite-length estimate uses the corrected bound
    from 4.2.1, p. 396. *)
Theorem federer_4_3_4 :
  exists S : R -> FM,
    (forall r, At r (inc (S r))) /\
    (forall r, inc (S r) = (2:R)^-1 *: (Plus r + Minus r)) /\
    (forall a b, (curve_variation S a b <= @current_normal_mass R h2 n U hU m.+1 T)%E) /\
    forall r, (muT (Level r) + muB (Level r))%E = 0%E ->
      {for (r : real_line_metric R), continuous (S : real_line_metric R -> FM)}.
Proof.
have [F [W [L [hW [hKW [hWU [hEq [hL [hLip _]]]]]]]]] :=
  @current_lipschitz_global_plateau_exists R n 1 U hU K f hf.
have hWInterior x : W x -> norm_domain_interior NX W x.
  move=> hx; apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).2.
  exact: open_nbhs_nbhs (conj hW hx).
have hF : @is_metric_lipschitz R XT YT setT F.
  apply: (@metric_lipschitz_of_bound R XT YT setT F L).
  split; first exact: ltW hL.
  by move=> x y _ _; rewrite !real_norm_metric_distanceE; exact: hLip.
pose hFU := @metric_local_lipschitz_domain_restriction R XT YT setT U
  F (fun _ _ => Logic.I) (metric_lipschitz_is_local hF).
pose g := fun x => p (F x).
pose hg := @slice_scalar_composed_project_continuous R n F hF.
have hAg x : spt m.+1 T x -> g x = u x.
  move=> hx; exact: (congr1 p (@hEq x (@hKW x hx))).
have hSptS x : spt (m+1)%N TS x -> W x.
  move=> hx; apply: hKW.
  have hK := @supported_normal_current_is_flat R h2 n m.+1 U hU K T (conj hN hTK).
  exact: (@flat_current_supported_support R h2 n (m+1)%N U hU K TS
    (@slice_scalar_flat_index_transport R h2 n U hU K m.+1 (m+1)%N
      (esym (addn1 m)) T hK) x hx).
pose A := @slice_scalar_mean_lift R h2 n m U hU g hg T hN K hTK.
exists A; split.
- move=> r.
  have hLocality rho :=
    @map_slice_form_contraction_locality R h2 n 0 m U hU W hWInterior hWU f F hf hFU
      (fun x hx => esym (@hEq x hx)) TS hFlat hSptS (map_slice_ball_form h2 (e r) rho)
      (map_slice_ball_form_baire h2 _ _).
  have hBall : forall rho, @map_slice_ball_quotient R h2 n 1 m U hU f hf TS hFlat (e r) rho =
      @map_slice_ball_quotient R h2 n 1 m U hU F hFU TS hFlat (e r) rho.
    by move=> rho; rewrite /map_slice_ball_quotient hLocality.
  have hAt := (@federer_4_3_4_flat_mean_exists R h2 n m U hU T hN K hTK F hF r).1.
  rewrite (@slice_scalar_mean_lift_inclusion R h2 n m U hU g hg T hN K hTK r).
  move=> psi.
  have hValues := funext (fun rho => congr1 (fun P => val m P psi) (hBall rho)).
  by rewrite hValues; exact: hAt psi.
- split.
    move=> r; rewrite (@slice_scalar_mean_lift_inclusion R h2 n m U hU g hg T hN K hTK r).
    by rewrite (@slice_scalar_relative_plus_equality R h2 n m U hU f hf T hN.1.1 hN.1.2 g hg hAg r)
      (@slice_scalar_relative_minus_equality R h2 n m U hU f hf T hN.1.1 hN.1.2 g hg hAg r).
  split.
    exact: (@slice_scalar_average_length_bound R h2 n m U hU g hg T hN K hTK).
  move=> r hZero.
  have hmT := distribution_representation_measure
    (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 n m.+1 U hU T hN.1.1)).
  have hmB := distribution_representation_measure
    (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 n m U hU (bd T) hN.1.2)).
  have ht := measure_nonnegative hmT (Level r).
  have hb := measure_nonnegative hmB (Level r).
  have hT0 : muT (Level r) = 0%E.
    have hLe := leeD (lexx (muT (Level r))) hb.
    rewrite adde0 hZero in hLe.
    apply/eqP; rewrite eq_le ht andbT.
    exact: hLe.
  have hB0 : muB (Level r) = 0%E.
    have hLe := leeD ht (lexx (muB (Level r))).
    rewrite add0e hZero in hLe.
    apply/eqP; rewrite eq_le hb andbT.
    exact: hLe.
  have hgT := @slice_scalar_relative_null_level R h2 n m U hU f T g hAg
    m.+1 T hN.1.1 (fun _ hx => hx) r hT0.
  have hgB := @slice_scalar_relative_null_level R h2 n m U hU f T g hAg
    m (bd T) hN.1.2 (@current_boundary_support_subset R h2 n m U hU T) r hB0.
  exact: (@slice_scalar_average_continuous_at R h2 n m U hU g hg T hN K hTK r hgT hgB).
Qed.

(** Source for [federer_4_3_4_mean]: the original slice identity in
    Federer 4.3.4, p. 440, for every real level. *)
Corollary federer_4_3_4_mean r : Slice r = (2:R)^-1 *: (Plus r + Minus r).
Proof.
have [S [hAt [hEq _]]] := federer_4_3_4.
by rewrite (map_slice_at_eq (hAt r)) hEq.
Qed.
End SliceScalarTheorem.
