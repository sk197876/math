(** OpenAI (2026), proof of Proposition 4.3.
    Integrate a test against the projected measures on both groups. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartRestriction InwardOpenSurface OpenTube TiltBlock ShapeTrace.
From Federer Require Import MeasureRestriction NormClassOneRestriction
  NormDifferentialLocal NormLinearDomainLaws NormBoundedLinearTopology
  NormMetric InnerNearestUP BorelRegularMeasureUP RadonMeasureUP.
From Allard Require Import AllardLocalIntegralDensity.
From OpenAI2026aer Require Import SeparationRestriction SeparationCount
  SeparationGroups ContactGroupTube NormalList ListMatching ConfigurationFibre
  DensityCount BorelJacobian.
From Federer Require Import NonnegativeSum.
From Federer Require Import CharacteristicBorel RealSubsetIntegralGraph
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUniqueness.
From Allard Require Import AllardLocalLimitStationary.
From OpenAI2026aer Require Import ContactGroupDomain ContactGroupIntegral
  WeightedImage RealIntegrals.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GroupImage.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation bundle A := (@metric_subset R GB (pt @^-1` A)).
Variables (S U W : set X) (k : R).
Local Notation base := (S `&` W).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation q := (@federer1959_nearest_point R n (closure base)).
Hypotheses (tube : @aer_nearest_tube R n m S U k) (ow : open W).
Variable V : set (bundle U) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation carrier := (U `&` measure_support mu).
Variables (Xi : E -> J) (D : E -> H) (curved : bool) (P : E -> H).
Hypothesis geo : aer_selection_tube k S Xi D curved V P.
Variable O : bool -> set X.
Hypothesis patch : @aer_contact_group_patch R n m S U W V O.
Local Notation oo b := (@aer_contact_group_open R n m S U W V O patch b).
Local Notation incl b := (@aer_contact_group_inside R n m S U W V O patch b).
Local Notation L := (bundle U).
Local Notation L0 b := (bundle (O b)).
Local Notation pos := (fun z : L => pt (set_val z)).
Local Notation V0 b := (@allard_local_open_restrict R n m U (O b) V).
Local Notation mu0 b := (@local_varifold_weight R n m (O b) (V0 b)).
Local Notation B0 b := (@aer_contact_group_tube R n m S U W k tube ow
  (O b) (oo b) (incl b)).
Local Notation i b := (@aer_contact_group_embed R n m S U W (O b) (incl b)).
Local Notation F := (fun z : L => p (pos z)).
Local Notation F0 b := (fun z : L0 b => q (pt (set_val z))).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation proj f :=
  (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation proj0 b f :=
  (measure_pushforward (F0 b) (measure_with_density (V0 b) (real_total_integrand f))).

(** Source for [aer_contact_group_geometry]: blueprint
    ct:separated, before eq:ct:group-budget. *)
Lemma aer_contact_group_geometry b :
    aer_selection_tube k base Xi D curved (V0 b) P.
Proof.
exact (@aer_contact_group_selection R n m S U W k tube ow V Xi D curved P geo
  (O b) (oo b) (incl b) (@aer_contact_group_proper R n m S U W V O patch b)).
Qed.

Variables (K : set X) (f : X -> line).
Hypotheses (ck : compact K) (kb : K `<=` base) (bf : is_borel_function f)
  (bound : forall x, `|f x| <= 1) (off : forall x, ~ K x -> f x = 0).
Section Weighted.
Variables (w : L -> line) (v : forall b, L0 b -> line).
Hypotheses (wn : forall z, 0 <= w z) (cw : continuous w)
  (vn : forall b z, 0 <= @v b z) (cv : forall b, continuous (@v b))
  (value : forall b z, @v b z = w (i b z)).

(** Source for [aer_contact_group_bundle_integral]: blueprint
    eq:ct:group-budget-sum. Use the same compact set above
    the support of the base test for both groups. *)
Theorem aer_contact_group_bundle_integral :
    exists a : bool -> R, int V (fun z => f (F z)*w z) (a true+a false) /\
      forall b, int (V0 b) (fun z => f (F0 b z)*@v b z) (a b).
Proof.
have [_ [_ [_ [_ [_ [integral [_ [proper smooth]]]]]]]] := geo.
pose C := (carrier `&` (p @^-1` K))%classic.
have cu : C `<=` U by move=> x [[ux _] _].
have pre := @allard_local_compact_preimage R n m U C
  (proper K ck (fun y ky => (@kb _ ky).1)) cu.
have cf : continuous F := aer_projected_continuous smooth.
pose G b := pos @^-1` O b.
have og b : open (G b).
  exact ((continuousP pos).1 (@aer_position_continuous R n m U) _ (oo b)).
have support z (sz : measure_support V z) (nz : f (F z) != 0) : C (pos z).
  split; first exact (@aer_bundle_support R n m U V integral.1 z sz).
  by apply: contrapT=> out; rewrite (@off _ out) eqxx in nz.
have both z (sz : measure_support V z) (nz : f (F z) != 0) :
    G true z <-> ~ G false z.
  have [cx hit] := support z sz nz.
  exact (aer_contact_group_cover patch cx (@kb _ hit).2).
have [a [part full]] := @aer_contact_group_cut_split R L X V
  integral.1.1 integral.1.2 F w (pos @^-1` C) cf wn cw pre f 1 bf ler01 bound
  support G (fun b => open_borel_set (og b)) both.
exists a; split=> // b.
have [_ [_ [_ [_ [_ [int0 [_ [_ low]]]]]]]] := aer_contact_group_geometry b.
have cf0 : continuous (F0 b) := aer_projected_continuous low.
have same := @aer_contact_group_embed_measure R n m S U W V (O b) (incl b).
have point z : F0 b z = F (i b z).
  exact (@aer_contact_group_nearest R n m S U W k tube (O b) (incl b)
    _ (set_valP z)).
exact (@aer_contact_group_cut_transfer R L (L0 b) X V (V0 b)
  integral.1.1 integral.1.2 int0.1.1 int0.1.2 F (F0 b) w (@v b) cf0 (@cv b) f bf
  (G b) (i b) (a b) (og b) same point (@value b) (part b)).
Qed.

End Weighted.

(** Source for [aer_contact_group_projected]: blueprint
    eq:ct:group-budget-sum. The unweighted case gives the
    integral of projected mass itself. *)
Theorem aer_contact_group_projected :
    exists a : bool -> R, int (measure_pushforward p mu) f (a true+a false) /\
      forall b, int (measure_pushforward q (mu0 b)) f (a b).
Proof.
have one : continuous (fun _ : L => (1 : line)) := @cst_continuous L line 1.
have one0 b : continuous (fun _ : L0 b => (1 : line)) := @cst_continuous (L0 b) line 1.
have [a [full part]] := @aer_contact_group_bundle_integral
  (fun _ => 1) (fun b _ => 1) (fun z => ler01) one one0 (fun _ _ => erefl).
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
exists a; split.
- apply: (@aer_real_pushforward R L V integral.1.1 X F f (a true+a false)).
  have eqn : (fun z => f (F z)*1) = (fun z => f (F z)).
    by apply: funext=> z; rewrite mulr1.
  by rewrite eqn in full.
move=> b; have h := part b.
have [_ [_ [_ [_ [_ [int0 _]]]]]] := aer_contact_group_geometry b.
apply: (@aer_real_pushforward R (L0 b) (V0 b) int0.1.1 X (F0 b) f (a b)).
have eqn : (fun z => f (F0 b z)*1) = (fun z => f (F0 b z)).
  by apply: funext=> z; rewrite mulr1.
by rewrite eqn in h.
Qed.

Variables (w : L -> line) (v : forall b, L0 b -> line).
Hypotheses (wn : forall z, 0 <= w z) (cw : continuous w)
  (vn : forall b z, 0 <= @v b z) (cv : forall b, continuous (@v b))
  (value : forall b z, @v b z = w (i b z)).

(** Source for [aer_contact_group_charge]: blueprint
    eq:ct:group-budget-sum. Apply the integral formula for
    a measure with density before projection. *)
Theorem aer_contact_group_charge :
    exists a : bool -> R, int (proj w) f (a true+a false) /\
      forall b, int (proj0 b (@v b)) f (a b).
Proof.
have [a [full part]] := @aer_contact_group_bundle_integral w v wn cw cv value.
have [_ [_ [_ [_ [_ [integral [_ [_ smooth]]]]]]]] := geo.
exists a; split.
- exact (@aer_weighted_image_integral R L X V integral.1.1 integral.1.2 F
    (aer_projected_continuous smooth) w wn cw f _ bf full).
move=> b.
have [_ [_ [_ [_ [_ [int0 [_ [_ low]]]]]]]] := aer_contact_group_geometry b.
exact (@aer_weighted_image_integral R (L0 b) X (V0 b) int0.1.1 int0.1.2 (F0 b)
  (aer_projected_continuous low) (@v b) (@vn b) (@cv b) f _ bf (part b)).
Qed.
End GroupImage.
