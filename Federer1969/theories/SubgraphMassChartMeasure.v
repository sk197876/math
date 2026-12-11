(** Federer (1969), 4.5.9 (1), proof on p. 486: "From 4.1.25 and 3.2.3
    we see that ||S|| = H^n restricted im g".  For the localised image
    g~_#(E^n restricted (-r, r)^n), the density |w| of
    SubgraphMassVariation equals the characteristic function of
    g~((-r, r)^n) almost everywhere, so the variation is
    H^n restricted g~((-r, r)^n) (2.4.10, p. 85, for a regular
    measure). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading FiniteExteriorPowers CurrentSpaces CurrentDomain
  CurrentCoefficientNorms FlatCurrentsUP CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentFlatLipschitzPushforwardSealed
  OpenEuclideanCharacteristicCurrent EuclideanLebesgueDimensions
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP
  TopologicalBorel MetricClosedBalls EuclideanNormClosedBalls
  CompactLipschitzImageOrientation
  CompactSummableMultivectors CompactSummableMultivectorAmbient
  CharacteristicFunctionSealed CurrentAreaNormalisedImageSealed
  CurrentAreaFibreDensitySealed CurrentAreaFibreDensitySummable
  CurrentOpenDensityActionUP CurrentOpenTotalDensityArithmetic
  CurrentTotalDensityCarrierAction RectifiableSetUP
  RectifiableCarrierPartialDensityVariation OpenSubspaceMeasure
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  MeasureDensityUP MeasureDensity SummableRealFunctionUP MeasureLpMembershipUP
  NormalTopSlab NormalTopSlabForm SubgraphGraphMap
  SubgraphLipschitzModification SubgraphBoxProduct SubgraphBoxAction
  SubgraphBoxTop SubgraphPushforwardImage SubgraphMassChart
  SubgraphMassFibre SubgraphMassVariation MeasureBasic MeasureFiniteClosure
  MeasureDensityTransfer RegularMeasureUP RegularCharacteristicDensity
  CharacteristicFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphRegularRestriction.
Variable R : realType.

(** Source for [subgraph_restrict_regular]: if mu is regular and B is
    mu measurable, then mu restricted B is regular (2.1.5, p. 56, with
    the hull of A n B and the complement of B); used for the carrier
    measure H^n restricted g~(B(0, c)) in Federer 4.5.9, proof of (1),
    p. 486.  Supporting lemma (supplied proof detail). *)
Lemma subgraph_restrict_regular (I : choiceType) (mu : set I -> \bar R)
    (hm : is_measure mu) (B : set I) :
  is_regular_measure mu -> measure_measurable mu B ->
  is_regular_measure (measure_restrict mu B).
Proof.
move=> hr hB A; have [D [hAD [hD eD]]] := hr (B `&` A).
exists (D `|` ~` B); split.
  move=> x hx; have [hb|hb] := pselect (B x); last by right.
  by left; apply: hAD.
split.
  apply: (measure_measurable_union (measure_restrict_is_measure hm B)).
    exact: measure_restrict_measurable.
  exact/measure_restrict_measurable/measure_measurable_complement.
rewrite /measure_restrict.
have -> : B `&` (D `|` ~` B) = B `&` D.
  apply/seteqP; split=> x [hx hy]; split=> //; last by left.
  by case: hy => // /(_ hx).
apply/eqP; rewrite eq_le; apply/andP; split.
  by apply: (measure_mono hm) => x [hx hy]; split=> //; exact: hAD.
by rewrite eD; apply: (measure_mono hm) => x [].
Qed.

(** Source for [subgraph_full_subspace_regular]: the measure induced on
    the subtype of the whole space by a regular measure is regular
    (2.1.2, p. 54; 2.1.5, p. 56); Federer 4.5.9, proof of (1), p. 486.
    Supporting lemma (supplied proof detail). *)
Lemma subgraph_full_subspace_regular (I : choiceType)
    (mu : set I -> \bar R) :
  is_regular_measure mu ->
  is_regular_measure (@open_subspace_measure R I setT mu).
Proof.
move=> hr A; have [D [hAD [hD eD]]] := hr (set_val @` A).
exists (set_val @^-1` D); split.
  by move=> x hx; apply: hAD; exists x.
have eImage (E : set I) :
    (@set_val I setT) @` ((@set_val I setT) @^-1` E) = E.
  apply/seteqP; split=> [_ [x hx <-]//|y hy].
  by exists (exist _ y (mem_set Logic.I)).
split; last by rewrite /open_subspace_measure eImage.
move=> T; rewrite /open_subspace_measure (hD (set_val @` T)).
have e1 : set_val @` (T `&` set_val @^-1` D) = set_val @` T `&` D.
  apply/seteqP; split=> [_ [x [hx hd] <-]|y [[x hx <-] hd]].
    by split=> //; exists x.
  by exists x.
have e2 : set_val @` (T `\` set_val @^-1` D) = set_val @` T `\` D.
  apply/seteqP; split=> [_ [x [hx hd] <-]|y [[x hx <-] hd]].
    by split=> //; exists x.
  by exists x.
by rewrite e1 e2.
Qed.

End SubgraphRegularRestriction.

Section SubgraphMassChartMeasure.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation IZ := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation IX :=
  (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation hFullZ :=
  (fun (x : Z) (_ : True) => norm_full_domain_interior NZ x).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation VN := (@current_vector_mass R h2 (n + 1) n).
Local Notation Qo r := (@subgraph_open_cube R n r).
Local Notation A r hr := (@open_euclidean_characteristic_current R h2 n setT
  hFullZ (Qo r) (@subgraph_open_cube_measurable R n r hr)).
Local Notation H := (@hausdorff_measure R IX n).
Local Notation W := (@compact_summable_multivector_space R h2 n n
  (fun _ : Z => True) hFullZ).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 n n
  (fun _ : Z => True) hFullZ).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation Kb r := (metric_closed_ball (0 : EZ) ((n%:R + 1) * r)).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation ft r := (subgraph_lipschitz_modification f r).
Local Notation gt r := (subgraph_graph_map (ft r)).
Local Notation Push r hr := (@CurrentFlatLipschitzPushforward.value R h2 n
  (n + 1) n setT setT hFullZ hU (gt r) (fun _ _ => Logic.I)
  (subgraph_modification_graph_local hLip hr) (A r hr)
  (@subgraph_open_cube_flat R h2 n r hr)).

(** Source for [subgraph_mass_chart_measure]: "From 4.1.25 ... we see
    that ||S|| = H^n restricted im g", Federer 4.5.9, proof of (1),
    p. 486, for the localised image: g~_#(E^n restricted (-r, r)^n) is
    representable by integration and its variation is
    H^n restricted g~((-r, r)^n), since its 4.1.25 density has mass 1 on
    g~((-r, r)^n) and 0 elsewhere, H^n almost everywhere (univalence of
    g~).  Supporting lemma (the 4.1.25 half, localised). *)
Lemma subgraph_mass_chart_measure r (hr : 0 < r) :
  exists hT : @is_integration_representable_current R h2 (n + 1) n
      setT hU (Push r hr), forall B : set UT,
    @NormalisedCurrent.measure R h2 (n + 1) n setT hU (Push r hr) hT B =
    H (gt r @` Qo r `&` set_val @` B).
Proof.
have [xi [hraw [w [hw [hae [hT eT]]]]]] :=
  subgraph_mass_chart_variation h2 hLip hr.
exists hT => B; rewrite eT.
have hH := @hausdorff_measure_is_measure R IX n.
have hHr : is_regular_measure H := borel_regular_is_regular hH
  (@hausdorff_measure_borel_regular R IX n).
have hC := subgraph_mass_carrier_measurable hLip hr.
pose phi := @open_subspace_measure R X setT
  (measure_restrict H (gt r @` Kb r)).
have hphi : is_measure phi := @open_subspace_measure_is_measure R _ _ _
  (measure_restrict_is_measure hH _).
have hphir : is_regular_measure phi.
  exact/subgraph_full_subspace_regular/subgraph_restrict_regular.
pose G : set UT := set_val @^-1` (gt r @` Qo r).
pose s := @CharacteristicFunction.value R UT G.
have hs : is_characteristic_function G s := CharacteristicFunction.laws _ _.
have hAE : measure_almost_equal phi
    (real_total_integrand (fun y : UT => VN (w (set_val y))))
    (real_total_integrand s).
  rewrite /measure_almost_equal /measure_almost_everywhere.
  apply/eqP; rewrite eq_le measure_nonnegative // andbT.
  rewrite -hae; apply: (measure_mono hH) => _ [_ [y hy <-]] hd.
  apply: hy; exists (VN (w (set_val y)))%:E.
  split; first exact/real_total_integrand_graph.
  apply/real_total_integrand_graph; congr (_%:E); apply/esym.
  have [hG|hG] := pselect (G y).
    rewrite (characteristic_on_set hs hG).
    exact: (subgraph_fibre_density_inside hraw hw hd hG).
  rewrite (characteristic_off_set hs hG).
  rewrite (subgraph_fibre_density_zero hraw hw hd hG).
  exact: (real_seminorm_zero (@current_vector_mass_real_norm R h2 (n + 1)
    n).1).
have hD := measure_density_almost_equal hphi (measure_with_density_laws _ _)
  hAE.
have hE := regular_characteristic_density hphi hphir hs.
rewrite (measure_density_unique hD hE B) /measure_restrict /phi.
rewrite /open_subspace_measure /measure_restrict.
congr (H _); apply/seteqP; split.
  move=> _ [_ [y [hyG hyB] <-]]; split; first exact: hyG.
  by exists y.
move=> _ [[x hx <-] [y hy ey]].
split; first by exists x => //; exact: subgraph_open_cube_closed_ball.
exists y => //; split=> //.
by rewrite /G /= ey; exists x.
Qed.

End SubgraphMassChartMeasure.
