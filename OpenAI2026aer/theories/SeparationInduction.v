(** OpenAI (2026), Proposition 4.3. The descending
    induction for the signed action in unit coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricSubsetBackground
  CompactMetricSubset CompactMetricFiniteRadon SubtypeCompactHausdorff
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP
  MeasureSubsetIntegral MeasureScaleIntegral SummableRealFunctionUP
  MeasureIntegralUniqueness RadonMeasureUP RadonBorelRegularity
  MeasurePushforward ProperMapUP RadonProperPushforward
  RadonWeightedPushforwardIntegral OpenSubspaceMeasure
  SubspaceBorelRegularMeasure RestrictedIntegralIdentity
  PartialZeroExtension MeasureIntegralGraphEquivalence
  FunctionLatticeUP CompactSupportFunctionUP.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From OpenAI2026aer Require Import ContactProbability ContactRadon.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  InnerNormedTopology NormMetricScaleContinuity.
From OpenAI2026aer Require Import ContactCell ContactRoom ContactWeight
  ContactTrace ContactPlacement ContactPlacementTests TotalVariation MassVariation
  ContactMassOrder ContactCombination ContactComponents ContactChart
  ContactAction LocalisationSigned.
From Federer Require Import StieltjesDistributionFunction.
From Federer Require Import DaniellIntegralUP MeasureBinaryAddition.

From OpenAI2026aer Require Import ContactChartComponents ContactChartBalls
  GaussianKernel GaussianCutoff GaussianProbes SeparationTranslation SeparationLocalisation SeparationChartData NearHitRates GaussianTail GaussianDivergence SeparationReach SeparationError SeparationTail
  SeparationVisitData SeparationVisitDerivative SeparationMesh
  SeparationFloor SeparationEnvelope SeparationDepth SeparationChild
  ContactVisits ContactNodeMass ContactGaussian ContactTransfer ContactMeasure
  LocalisationBackground InwardSignedWeight SeparationLineage SeparationRules
  SeparationVisitPoint SeparationVisitRates SeparationVisitChart SeparationLarge
  SeparationCutoff SeparationCells SeparationDescent SeparationTerminal.

From Federer Require Import Hom RealPower RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP CircularTrigonometryUP CircularTrigonometrySealed.

From OpenAI2026aer Require Import ContactBad.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationInduction.
Variables (R : realType) (n : nat).
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].

Variables j q : nat.
Local Notation listQ := ('I_q -> R_n R j)%type.
Local Notation cb := (@metric_closed_ball R V).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation test := (@aer_inward_signed_weight R V).
Local Notation measure := (set X -> \bar R).

Local Notation total := (@aer_contact_total R V).
Local Notation env := (@aer_separation_envelope R).
Local Notation rb := (@aer_separation_bottom R).
Local Notation price := (@aer_far_coefficient R).
Local Notation act := (@aer_contact_combination R V).
Local Notation coeff := (@aer_contact_ball_constant R n).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation z0 := (pow (2*pi) (-(n%:R/2))).
Local Notation K := ((4*((20:R)+1))^+n).
Local Notation c := (E 1*(1+(4+8*K)+1)).

(** Source for [aer_separation_induction]: blueprint
    eq:ct:separated-estimate. The upper bound on the
    signed integral follows from the estimate on the
    small balls and the comparisons on the chart.
    The number of generations and the price of each
    generation are independent of the test. *)
Theorem aer_separation_induction (D N J C A A1 Cg k J0 P : R) :
  1 <= D -> 2 <= N -> 0 <= J -> 4*N*n%:R+1 <= J -> 4*n%:R+1 <= J ->
  2^+n*2 <= coeff*D -> 1 <= C -> 0 <= A -> 0 <= A1 -> 0 <= Cg -> 0 < k ->
  0 <= J0 -> 0 <= P -> P+1 <= N ->
  exists H : R, 2 <= H /\
  forall (T b gamma : R) (Z : set X) (proj ref var tilt cost far : measure)
    (q0 a f : R) (maj : X -> R -> listQ -> Prop) (u : listQ)
    (mn : is_measure proj) (rn : is_radon_measure proj)
    (mh : is_measure ref) (rh : is_radon_measure ref),
    H <= L T -> (L T)^+201 <= b -> b <= T -> rb b T/T^+2 <= 1 ->
    0 <= gamma -> gamma <= E (-(k*T)) -> 0 < a -> 0 <= q0 -> 0 <= f ->
    aer_total_variation (aer_mass_action mn rn mh rh q0) var ->
    is_measure tilt -> is_radon_measure tilt ->
    is_measure cost -> is_radon_measure cost ->
    is_measure far -> is_radon_measure far ->
    (forall Y, (far Y <= tilt Y)%E) ->
    @aer_separation_refinement R n j q Z var tilt cost a D N J b T f maj u ->
    @aer_separation_small_rule R n j q Z proj ref var tilt cost far q0
      a D N J b T f maj u C A1 ->
    @aer_separation_scalar_rule R n Z var tilt cost a D N J b T A ->
    @aer_separation_variation_rule R n Z proj ref var tilt cost q0 a T
      mn rn mh rh Cg gamma J0 ->
    forall x0, cb x0 4 `<=` Z ->
    (a%:E * total var tilt cost (cb x0 4%R) <= (E (-T))%:E)%E ->
    maj x0 1 u -> forall w, test x0 1 w ->
    a*act proj ref tilt cost far q0 C (price T) w <= pow T (-P)*E (-T).
Proof.
move=> d1 n2 jp gain growth norm c1 an a1 cg kp jn pn order.
have dp := lt_le_trans ltr01 d1.
have kn := exprn_ge0 n (mulr_ge0 (ler0n R 4)
  (addr_ge0 (ler0n R 20) ler01)).
have en := ltW (real_exponential_positive laws 1).
have cn : 0 <= c := mulr_ge0 en (addr_ge0 (addr_ge0 ler01
  (addr_ge0 (ler0n R 4) (mulr_ge0 (ler0n R 8) kn))) ler01).
have cs := mulr_ge0 (mulr_ge0 an cn) (mulr_ge0 kn en).
have [D0 [dn cutoff]] := @aer_separation_cutoff R n.
have [B [H [bp [hp large]]]] := @aer_separation_large R n D C dp c1.
have [h0 [h2 visit]] := @aer_separation_visit_chart R n C _ B c1 cs (ltW bp).
have [H0 [high rates]] := @aer_separation_visit_rates R n (Num.max H h0)
  D N J A1 C Cg k J0 D0 z0.
exists H0; split=> //.
move=> T b gamma Z proj ref var tilt cost far q0 a f maj u mn rn mh rh
  big poly bt bottom gn small ap qp fn tv mp pr mq rq mf rf sub
  carry local0 scalar variation x0 zone mass0 good.
have [[x4 both wide0 top] [ct kt thick ok wide] [dt nt coeff0 t4] c0
      [cheap child]] := rates T big (le_trans poly bt).
rewrite ge_max in both; have /andP[ht h0t] := both.
have size : 16+J*(20*N+7) <= L T.
  by apply: le_trans _ wide0; rewrite lerDl mulr_ge0 ?ler0n.
have t1 := le_trans (ler1n R 40) t4.
have x2 := le_trans high big.
have mt := @aer_contact_total_measure R V var tilt cost (aer_total_measure tv) mp mq.
have terminal := @aer_separation_terminal R n proj ref var tilt cost far q0 C
  (price T) a T mn rn mh rh mp pr mq rq mf rf tv qp c1 c0 sub (ltW ap).
have c2 : 1 <= 2+(16:R)^+n.
  by apply: le_trans (ler1n R 2) _; rewrite lerDl exprn_ge0 ?ler0n.
have pay := addr_ge0 (le_trans ler01 c1) (ler0n R 3).
pose I w := a*act proj ref tilt cost far q0 C (price T) w.
pose eta := A1*E (-((L T)^+3)).
have eta0 : 0 <= eta := mulr_ge0 a1 (ltW (real_exponential_positive laws _)).
have init : (a%:E * total var tilt cost (cb x0 (4*1)%R) <= (E (-T))%:E)%E.
  by rewrite mulr1.
refine (@aer_separation_root_price R n j q Z (total var tilt cost) a D J b T f
  maj u I N (2+16^+n) (C+3) eta mt (ltW ap) t1 c2 pay cheap terminal local0 _
  x0 P d1 jp fn bottom pn order coeff0 zone init good).
move=> i idx p pp step x r state above w wt.
have [/andP[rp r1] low inside bound _] := state.
refine (large J N T b r i n2 t1 ht gain size poly bt (ltnW idx) r1 above
  x a q0 (price T) proj ref var tilt cost far mn rn mh rh w ap qp c0 tv
  mp pr mq rq mf rf sub bound rp wt p pp _).
move=> h y s fh hr background strict upper bounds sr near signs.
pose z := y-@aer_contact_displacement R n x r.
have yz : mdist x z <= r by rewrite /z aer_contact_unshift_centre.
have [g [eta1 [df [cut extend inner cap]]]] := cutoff x z r rp yz.
have cf := aer_chart_cutoff_continuous cut.
have off v (out : ~ cb x (4*r) v) := (aer_cutoff_outside cut out).1.
refine (@aer_separation_visit_point R n x r a proj ref var tilt cost far q0
  rp ap mn rn mh rh mp pr mq rq mf rf qp tv sub y g cf (aer_cutoff_values cut)
  off T N k gamma Cg J0 D0 C D A J b s p eta i eta1 df n2 t4 x4
  poly bt size top nt cg ct kp kt gn small jn (ltW dn) thick ok wide c1 c0
  an jp (introT andP (conj (ltW dp) dt)) gain growth norm (ltnW idx) r1 low bound
  B h0 h w visit h0t sr near cut cap inner background fh hr signs bounds strict upper
  _ _ pp eta0 child _).
- move=> y0 v _ low0 /andP[vp _] small0 fit.
  have level : ((2*i).+2 <= 2*aer_separation_depth N T+4)%N.
    by rewrite -add2n -mulnS; exact (leq_trans (leq_mul (leqnn 2) idx) (leq_addr _ _)).
  exact (scalar _ y0 v level low0 vp (le_trans small0 r1)
    (fun z1 hz => inside _ (fit z1 hz))).
- move=> v sv.
  have vp := lt_le_trans (real_exponential_positive laws _) (le_trans (andP sr).1 (andP sv).1).
  have room := @aer_separation_mesh_room R T v N r (le_trans (ler1n R 2) n2) t1 vp (andP sv).2.
  exact (variation z r g eta1 df rp r1 (extend Z inside) v vp room).
exact (@aer_separation_cells R n j q Z (total var tilt cost) a D J b T f
  maj u I N eta n2 t4 x2 poly carry local0 i p x r s idx step state sr).
Qed.
End SeparationInduction.
