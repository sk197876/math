(** Allard and Almgren (1976), 3(2)--(4), p. 90. Apply the
    reciprocal-density and arc arguments on the countably many
    regular spherical cuts and carry the original local weight. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology cardinality.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom
  CoveringFamilyUP HausdorffMeasure PositiveRadiusLimits MeasureUP MeasureBasic BorelRegularMeasureUP
  MeasureRestriction MeasurePushforward MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP RadonBorelRegularity
  MeasureSupport MeasureSupportUP MetricSubsetBackground MetricDensities PartialFunctionUP FiniteEuclideanDerivationContext
  SummableRealFunctionUP EuclideanSubmanifoldUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures AllardLocalVarifolds
  AllardLocalWeightRegularity AllardLocalFirstVariation AllardFirstVariationFunctional
  AllardCompactnessStatement AllardLocalVarifoldRestriction AllardLocalIntegralDensity.
From Allard1976 Require Import SphericalCutCoreCover SphericalCutLocalNormalization StationaryDensityReciprocal
  StraightArcCountableCover.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalStationaryStraightArcs.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation A := (@allard_local_to_ambient R n 1 U V).
Local Notation mu := (local_varifold_weight V).
Local Notation eta := (@allard_local_total_first_variation R n 1 U V).
Local Notation B := (@metric_open_ball R X).
Local Notation cut G := (measure_restrict A (pi @^-1` G)).

Theorem allard_almgren_3_local_stationary_straight_arc_carrier :
  open U -> @is_local_integral_varifold R n 1 U V -> eta U=0%E ->
  exists C : set (set X),
    countable C /\ (forall D, C D -> allard_almgren_3_relative_straight_arc mu U D) /\
    mu (U `\` (\bigcup_(D in C) D))=0%E.
Proof.
move=> open_U integral_V stationary.
have is_V := integral_V.1.
have measure_mu := local_varifold_weight_is_measure is_V.
have [W [W_countable [covers core]]] := @allard_almgren_3_local_finite_core_cover R n U V open_U is_V stationary.
have [theta [theta1 [actual [lower [upper measured]]]]] :=
  @allard_almgren_3_stationary_reciprocal_density R n U V open_U integral_V stationary.
have choose_cover G : exists C : set (set X), W G ->
    countable C /\ (forall D, C D -> allard_almgren_3_relative_straight_arc mu U D) /\
    mu (G `\` (\bigcup_(D in C) D))=0%E.
  case: (pselect (W G))=> [W_G|outside]; last by exists set0; move=> included; exact: False_rect _ (outside included).
  have [open_G [G_U [is_cut [finite_weight [finite_variation still]]]]] := core G W_G.
  pose nu := varifold_weight (cut G).
  have [measure_nu radon_nu] := allard_3_1 is_cut.
  have regular_nu := radon_borel_regular measure_nu radon_nu.
  have context := @finite_euclidean_centered_derivation_context R n nu measure_nu regular_nu finite_weight.
  have same S : S `<=` G -> nu S=mu S.
    move=> S_G; rewrite /nu /local_varifold_weight /varifold_weight /measure_pushforward /measure_restrict.
    congr (A _); apply/seteqP; split=> z; first by case.
    by move=> hz; split; first exact: S_G.
  have support x : G x -> measure_support nu x -> measure_support mu x.
    move=> Gx support_x.
    apply: (measure_support_neighborhood_law (measure_support_specification mu) x).2=> O open_O Ox null.
    apply: ((measure_support_neighborhood_law (measure_support_specification nu) x).1
      support_x (G `&` O) (openI open_G open_O) (conj Gx Ox)).
    rewrite (@same (G `&` O) (fun _ hz => hz.1)).
    by apply: (measure_null_subset measure_mu _ null)=> z [].
  have support_back x : G x -> measure_support mu x -> measure_support nu x.
    move=> Gx support_x.
    apply: (measure_support_neighborhood_law (measure_support_specification nu) x).2=> O open_O Ox null.
    apply: ((measure_support_neighborhood_law (measure_support_specification mu) x).1
      support_x (G `&` O) (openI open_G open_O) (conj Gx Ox)).
    rewrite -(@same (G `&` O) (fun _ hz => hz.1)).
    by apply: (measure_null_subset measure_nu _ null)=> z [].
  have actual_nu x : G x -> measure_support nu x ->
      partial_function_graph (metric_density 1 nu) x (theta x)%:E.
    move=> Gx support_x.
    apply: (@allard_density_local_agreement R X 1 nu mu G x open_G Gx same _).2.
    exact: (actual x (G_U x Gx) (support x Gx support_x)).
  have lower_nu x : G x -> measure_support nu x -> exists D, 0 < D /\
      forall r, 0 < r < D -> ((theta x*(2*r))%:E <= nu (B x r))%E.
    move=> Gx support_x.
    have [e e0 inside] := (metricType_numDomainType.nbhs_mdistP x G).1
      (open_nbhs_nbhs (conj open_G Gx)).
    have [D [D0 bound]] := lower x (G_U x Gx) (support x Gx support_x).
    exists (Num.min e D); split; first by rewrite lt_min e0 D0.
    move=> r /andP[r0 small].
    move: small; rewrite lt_min=> /andP[re rD].
    rewrite same; first by apply: bound; rewrite r0 rD.
    by move=> z near; exact: inside z (lt_trans near re).
  have upper_nu x t : G x -> measure_support nu x -> theta x < t -> exists d, 0 < d /\
      forall z, measure_support nu z -> B x d z -> theta z <= t.
    move=> Gx _ below.
    have [d [d0 bound]] := upper x t (G_U x Gx) below.
    exists d; split; first exact d0.
    by move=> z _ near; exact: ltW (bound z near).2.
  have segments := @allard_almgren_3_almost_everywhere_normalized_segments R n (cut G) G theta
    is_cut open_G finite_variation still finite_weight context (measured nu measure_nu regular_nu) theta1
    actual_nu lower_nu upper_nu.
  have [C [C_countable [arcs null]]] := @allard_almgren_3_countable_straight_arc_carrier R n (cut G) G is_cut segments.
  exists C=> _; split; first exact C_countable.
  split.
  - move=> D in_C.
    have [x [y [a [r [distinct [ball_G [same_D [O [open_O open_D]]]]]]]]] := arcs D in_C.
    exists x,y,a,r; split; first exact distinct.
    split; first exact: subset_trans ball_G G_U.
    split; first exact same_D.
    exists (G `&` O); split; first exact: openI open_G open_O.
    apply/seteqP; split=> z.
    + move=> Dz.
      have Gz : G z by apply: ball_G; move: Dz; rewrite same_D=> -[].
      have [support_z Oz] : (measure_support nu `&` O) z by rewrite -open_D.
      exact: (conj (support z Gz support_z) (conj Gz Oz)).
    move=> [support_z [Gz Oz]].
    rewrite open_D; exact: (conj (support_back z Gz support_z) Oz).
  rewrite -same; last by move=> z [].
  exact null.
have [C C_law] := choice choose_cover.
pose union := \bigcup_(G in W) C G.
exists union; split.
- exact: (bigcup_countable W_countable (fun G W_G => (C_law G W_G).1)).
split.
- move=> D [G W_G in_D]; exact: (C_law G W_G).2.1 D in_D.
have cover : U `\` (\bigcup_(D in union) D) `<=` \bigcup_(G in W) (G `\` (\bigcup_(D in C G) D)).
  move=> z [Uz outside].
  have [G W_G Gz] := covers z Uz.
  exists G=> //; split=> //.
  move=> [D D_C Dz]; apply: outside.
  exists D=> //; by exists G.
apply: (measure_null_subset measure_mu cover).
apply: (@measure_null_countable_union R X [the choiceType of set X] mu measure_mu _ _ W_countable).
by move=> G W_G; exact: (C_law G W_G).2.2.
Qed.

End LocalStationaryStraightArcs.
