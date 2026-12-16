(** OpenAI (2026), proof of Proposition 4.3.
    Projected mass, tilt and curvature charges on each group. *)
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
From OpenAI2026aer Require Import ContactGroupImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GroupCharge.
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
Local Notation tilt := (aer_tube_tilt tube).
Local Notation tilt0 b := (aer_tube_tilt (B0 b)).
Local Notation wt := (@aer_tube_weight R n m S U Xi D curved).
Local Notation wt0 b := (@aer_tube_weight R n m base (O b) Xi D curved).
Local Notation nu := (measure_pushforward p mu).
Local Notation nu0 b := (measure_pushforward q (mu0 b)).
Local Notation tau A := ((proj tilt A + proj wt A)%E).
Local Notation tau0 b A := ((proj0 b (tilt0 b) A + proj0 b (wt0 b) A)%E).

Variables (K : set X).
Hypotheses (ck : compact K) (kb : K `<=` base).

(** Source for [aer_contact_group_charges]: blueprint
    eq:ct:group-budget-sum. The three measures split with the
    same test and no change of the reference tensor. *)
Theorem aer_contact_group_charges (f : X -> line) :
    is_borel_function f -> (forall x, `|f x| <= 1) ->
    (forall x, ~ K x -> f x = 0) ->
    exists n0 e d : bool -> R,
      [ /\ int nu f (n0 true+n0 false), int (proj tilt) f (e true+e false),
        int (proj wt) f (d true+d false) &
        forall b, [ /\ int (nu0 b) f (n0 b),
          int (proj0 b (tilt0 b)) f (e b) & int (proj0 b (wt0 b)) f (d b) ] ].
Proof.
move=> bf high off.
have [sf [tensor [dh _]]] := geo.
have geom := @aer_contact_group_geometry R n m S U W k tube ow V Xi D curved P geo O patch.
have vals b := @aer_contact_group_embed_value R n m S U W k tube ow Xi D curved
  (O b) (oo b) (incl b).
have tv b z : tilt0 b z = tilt (i b z) by have [_ h _] := vals b z.
have wv b z : wt0 b z = wt (i b z) by have [_ _ h] := vals b z.
have wc b : continuous (wt0 b : bundle (O b) -> line).
  have [sf0 [tensor0 [dh0 _]]] := geom b.
  exact (@aer_tube_weight_continuous R n m base (O b) k (B0 b)
    Xi D curved sf0 tensor0 dh0).
have split := @aer_contact_group_charge R n m S U W k tube ow V Xi D curved P geo
  O patch K f ck kb bf high off.
have [n0 [hn gn]] := @aer_contact_group_projected R n m S U W k tube ow V Xi D
  curved P geo O patch K f ck kb bf high off.
have [e [he ge]] := split tilt (fun b => tilt0 b)
  (aer_tube_tilt_nonnegative tube) (@aer_tube_tilt_continuous R n m S U k tube)
  (fun b => aer_tube_tilt_nonnegative (B0 b))
  (fun b => @aer_tube_tilt_continuous R n m base (O b) k (B0 b)) tv.
have [d [hd gd]] := split wt (fun b => wt0 b)
  (@aer_tube_weight_nonnegative R n m S U Xi D curved)
  (@aer_tube_weight_continuous R n m S U k tube Xi D curved sf tensor dh)
  (fun b => @aer_tube_weight_nonnegative R n m base (O b) Xi D curved) wc wv.
by exists n0,e,d; split=> // b; split.
Qed.

Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation law := (@CharacteristicFunction.laws R X).

(** Source for [aer_contact_group_energy]: blueprint
    eq:ct:group-budget-sum. On a Borel subset of the patch,
    the energy of the two groups adds exactly. *)
Theorem aer_contact_group_energy (A : set X) :
    borel_set A -> A `<=` K ->
    tau A = (tau0 true A + tau0 false A)%E.
Proof.
move=> ba ak.
have bf := (@borel_iff_characteristic_borel R X A).1 ba.
have high x : `|chi A x| <= 1.
  case: (pselect (A x))=> ax.
  - by rewrite (characteristic_on_set (law _) ax) normr1.
  by rewrite (characteristic_off_set (law _) ax) normr0 ler01.
have off x (out : ~ K x) : chi A x = 0.
  exact (characteristic_off_set (law _) (fun ax => out (ak _ ax))).
have [n0 [e [d [_ he hd parts]]]] := aer_contact_group_charges bf high off.
have [_ [_ [_ [_ [_ [integral [_ [_ smooth]]]]]]]] := geo.
have cF : continuous F := aer_projected_continuous smooth.
have rule (w : L -> R) (a : R) (wn : forall z, 0 <= w z)
    (test : int (proj w) (chi A) a) : proj w A = a%:E.
  have md := @aer_weighted_image_measure R L X V integral.1.1 F w wn.
  have mb := @aer_weighted_image_borel R L X V integral.1.1 integral.1.2 F cF w wn A ba.
  exact (measure_integral_unique (aer_characteristic_integral md mb) test).
have part b : tau0 b A = (e b + d b)%:E.
  have [_ [_ [_ [_ [_ [int0 [_ [_ low]]]]]]]] :=
    @aer_contact_group_geometry R n m S U W k tube ow V Xi D curved P geo O patch b.
  have cF0 : continuous (F0 b) := aer_projected_continuous low.
  have eqn (w : L0 b -> R) (a : R) (wn : forall z, 0 <= w z)
      (test : int (proj0 b w) (chi A) a) : proj0 b w A = a%:E.
    have md := @aer_weighted_image_measure R (L0 b) X (V0 b) int0.1.1 (F0 b) w wn.
    have mb := @aer_weighted_image_borel R (L0 b) X (V0 b) int0.1.1 int0.1.2
      (F0 b) cF0 w wn A ba.
    exact (measure_integral_unique (aer_characteristic_integral md mb) test).
  have [_ pe pd] := parts b.
  by rewrite (eqn _ _ (aer_tube_tilt_nonnegative (B0 b)) pe)
    (eqn _ _ (@aer_tube_weight_nonnegative R n m base (O b) Xi D curved) pd) -EFinD.
rewrite (rule _ _ (aer_tube_tilt_nonnegative tube) he)
  (rule _ _ (@aer_tube_weight_nonnegative R n m S U Xi D curved) hd) !part -!EFinD.
by congr (_%:E); ring.
Qed.

(** Source for [aer_contact_group_energy_bound]: blueprint
    eq:ct:group-budget. Either summand is bounded by the total. *)
Lemma aer_contact_group_energy_bound b (A : set X) :
    borel_set A -> A `<=` K -> (tau0 b A <= tau A)%E.
Proof.
move=> ba ak.
have pos c : (0 <= tau0 c A)%E.
  have [_ [_ [_ [_ [_ [int0 _]]]]]] :=
    @aer_contact_group_geometry R n m S U W k tube ow V Xi D curved P geo O patch c.
  exact (adde_ge0 (measure_nonnegative (@aer_weighted_image_measure R (L0 c) X (V0 c)
    int0.1.1 (F0 c) (tilt0 c) (aer_tube_tilt_nonnegative (B0 c))) A)
    (measure_nonnegative (@aer_weighted_image_measure R (L0 c) X (V0 c)
      int0.1.1 (F0 c) (wt0 c) (@aer_tube_weight_nonnegative R n m base (O c) Xi D curved)) A)).
rewrite (aer_contact_group_energy ba ak); case: b.
- by rewrite -[tau0 true A in leLHS]adde0; exact (leeD (lexx _) (pos false)).
by rewrite -[tau0 false A in leLHS]add0e; exact (leeD (pos true) (lexx _)).
Qed.
End GroupCharge.
