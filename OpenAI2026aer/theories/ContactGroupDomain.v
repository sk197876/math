(** OpenAI (2026), proof of Proposition 4.3.
    Apply the open restriction to a separated list of heights. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GroupDomain.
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

(** Source for [aer_contact_group_patch]: blueprint ct:separated,
    before eq:ct:group-budget. Both restrictions use the same
    open part of the reference surface. *)
Record aer_contact_group_patch (B : bool -> set X) : Prop := {
  (** Source for [aer_contact_group_open]: blueprint ct:separated,
      after eq:ct:bottom-sup. *)
  aer_contact_group_open : forall b, open (B b);
  (** Source for [aer_contact_group_inside]: blueprint ct:separated,
      after eq:ct:bottom-sup. *)
  aer_contact_group_inside : forall b, B b `<=` (U `&` (p @^-1` W));
  (** Source for [aer_contact_group_proper]: blueprint ct:separated,
      before eq:ct:group-budget. *)
  aer_contact_group_proper : forall b, @aer_proper_on_support R n m (B b)
    (@allard_local_open_restrict R n m U (B b) V) p base;
  (** Source for [aer_contact_group_cover]: blueprint ct:separated,
      after eq:ct:bottom-sup. *)
  aer_contact_group_cover : forall x, carrier x -> W (p x) ->
    (B true x <-> ~ B false x)
}.

Variables (d Q : nat) (a : 'I_Q -> R_n R d) (g : 'I_Q -> bool) (t : R).
Local Notation hZ := (@euclidean_inner_productP R d).
Local Notation Z := (inner_metric_space hZ).
Variable z : X -> Z.
Local Notation O := (@aer_group_domain R n U p d Q a g t W z).
Local Notation Vo b := (@allard_local_open_restrict R n m U (O b) V).
Local Notation count b := (@aer_density_count R n m (O b) (Vo b) q P).
Local Notation size := (@aer_group_count Q g).
Hypotheses (tp : 0 < t) (sep : @aer_separated_groups R d Q a g t)
  (cz : forall x, U x -> {for x, continuous z}).

Local Lemma nearest_continuous : forall x, U x -> {for x, continuous p}.
Proof.
have [_ [_ [_ [_ [_ [_ [_ [_ smooth]]]]]]]] := geo.
exact (@aer_class_one_continuous_at R n U p P smooth).
Qed.

(** Source for [aer_contact_group_domain]: blueprint
    ct:separated, before eq:ct:group-budget. Properness follows
    by removing the opposite open part of the support. *)
Theorem aer_contact_group_domain (qp : (0 < Q)%N) :
    (forall x, carrier x -> W (p x) -> aer_list_distance qp a (z x) <= t) ->
    aer_contact_group_patch O.
Proof.
move=> small.
have [_ [_ [_ [_ [_ [integral [_ [proper _]]]]]]]] := geo.
have ou := aer_tube_open tube.
constructor.
- exact (@aer_group_open R n U p d Q a g t W z ou ow nearest_continuous cz).
- by move=> b x [ux [wx _]].
- move=> b; exact (@aer_group_proper R n m U V p d Q a g t W z tp sep
    ou ow nearest_continuous cz qp small b S integral.1 proper).
move=> x cx wx.
exact (@aer_group_cover R n m U V p d Q a g t W z tp sep qp small x true cx wx).
Qed.

(** Source for [aer_contact_group_count]: blueprint ct:separated,
    before eq:ct:group-budget. On the counted points the
    nearest point of the smaller base equals that of the original
    surface, including on exceptional fibres. *)
Lemma aer_contact_group_count b y :
    count b y = @aer_density_count R n m (O b) (Vo b) p P y.
Proof.
rewrite /aer_density_count.
have eqn x (ox : O b x) : q x = p x.
  exact (@aer_inward_open_nearest R n m S U W k tube x (conj ox.1 ox.2.1)).2.
congr nonnegative_sum; apply/seteqP; split=> x [hit point]; split=> //;
  by move: hit; rewrite /= (eqn _ point.1).
Qed.

(** Source for [aer_contact_group_majority]: blueprint
    ct:separated, before eq:ct:group-budget. The same exceptional
    set works for both restrictions. *)
Theorem aer_contact_group_majority (nu : set X -> \bar R) (A : set X)
    (u : 'I_Q -> R_n R d) (e f delta : R) :
    is_measure nu -> A `<=` W ->
    @aer_majority_configuration R n m U V p P d Q z nu A u e delta ->
    aer_matches u a f -> e+f <= t ->
    (nu (A `&` ~` [set y | forall b, count b y = ((size b)%:R)%:E])
      <= delta%:E * nu A)%E.
Proof.
move=> mn sub majority close le.
have same b : count b = @aer_density_count R n m (O b) (Vo b) p P.
  by apply: funext=> y; exact (aer_contact_group_count b y).
have point : [set y | forall b, count b y = ((size b)%:R)%:E] =
    [set y | forall b, @aer_density_count R n m (O b) (Vo b) p P y = ((size b)%:R)%:E].
  by apply/seteqP; split=> y h b; have := h b; rewrite same.
rewrite point.
exact (@aer_group_majority R n m U V p P d Q a g t W z tp sep (aer_tube_open tube)
  ow nearest_continuous cz nu A u e f delta mn sub majority close le).
Qed.
End GroupDomain.
