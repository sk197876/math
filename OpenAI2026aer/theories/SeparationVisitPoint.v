(** OpenAI (2026), Proposition 4.3. Apply the integral
    and derivative estimates at a point of contact. *)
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
  SeparationFloor SeparationEnvelope SeparationVisitScale SeparationVisitMass SeparationVisitBounds
  SeparationVisitChart SeparationChainMass SeparationDepth SeparationChild
  ContactVisits ContactNodeMass ContactGaussian ContactTransfer ContactMeasure
  LocalisationBackground InwardSignedWeight.

From Federer Require Import Hom RealPower RealExponentialUP RealExponentialSealed
  RealExponentialLaws RealCurveDerivativeUP CircularTrigonometryUP CircularTrigonometrySealed.

From OpenAI2026aer Require Import ContactBad ContactBorelSource.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationVisitPoint.
Variables (R : realType) (n : nat).
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variable x : X.
Variable r : R.
Let l := 16*r.
Local Notation D := (@metric_closed_ball R V x (4*r)).
Local Notation S := (@aer_contact_cube R n l).
Local Notation Z := [the metricType R of (@metric_subset R V S)].
Local Notation measure := (set X -> \bar R).
Variable a : R.
Local Notation place := (@aer_contact_placed_measure R n x r a).
Variables N H rho P Q F : measure.
Variable q : R.
Local Notation tau := (@aer_contact_total R V rho P Q).
Local Notation T := (place tau).

Local Notation V0 := (@radon_value R Z).
Local Notation term mu := (V0 (place mu)).
Hypotheses (rp : 0 < r) (ap : 0 < a).
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (mf : is_measure F) (rf : is_radon_measure F).
Hypothesis qp : 0 <= q.
Hypothesis tv : aer_total_variation (aer_mass_action mn rn mh rh q) rho.
Hypothesis far : forall U, (F U <= P U)%E.

Local Notation j := (fun z : Z => (set_val z : X)).
Local Notation d := (@aer_contact_displacement R n x r).
Local Notation weight := (@aer_contact_placed_weight R n x r).
Local Notation v := (@radon_value R V).
Local Notation signed := (aer_mass_action mn rn mh rh q).
Variables (y : X) (f : X -> line).
Hypotheses (cf : continuous f) (fr : forall u, 0 <= f u <= 1)
  (off : forall u, ~ D u -> f u = 0).
Local Notation gg s := (aer_local_gaussian (y-d) s f).
Local Notation w s := (fun z : Z => weight f (j z)*@aer_gaussian R V y s n (j z)).
Local Notation M s := (a*signed (gg s)).
Local Notation R0 mu s := (a*v mu (gg s)).
Local Notation I := (V0 T).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation pow := (@real_power R).
Local Notation J := (@aer_far_coefficient R).
Local Notation cb := (@metric_closed_ball R V).
Local Notation mu := (measure_pushforward j T).
Local Notation b := (fun x => (a%:E * tau x)%E).
Local Notation energy := (fun A => (P A+Q A)%E).
Local Notation K := ((4*((20:R)+1))^+n).
Local Notation c := (E 1*(1+(4+8*K)+1)).
Local Notation G t := (fun z : Z => @aer_gaussian R V y t n (j z)).
Local Notation charge g := (a*(v rho g+v P g+v Q g)).
Local Notation deriv := (@has_real_curve_derivative R).


Variables (t p k gamma C J0 D0 C0 D1 A J1 b0 s p1 p2 : R) (i : nat)
  (eta : X -> R) (df : R_n R n -> Hom (R_n R n) R^o).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation z0 := (pow (2*pi) (-(n%:R/2))).
Local Notation W0 u := (aer_gaussian_weight (y-d) u).
Local Notation delta := (E (-t)).
Local Notation e := (pow t (-p)).
Local Notation top := (r/pow t (4* p)).
Local Notation bottom := (@aer_separation_bottom R b0 t).
Local Notation mesh := (@aer_separation_mesh R t).
Local Notation env := (@aer_separation_envelope R J1 t).
Local Notation cc := (@aer_child_constant R n 20).
Local Notation depth := (@aer_separation_depth R p t).
Local Notation coeff := (@aer_contact_ball_constant R n).
Local Notation l0 := (@aer_contact_midpoint R n l).
Local Notation cs := (A*c*(K*E 1)).
Local Notation Ga := (@aer_contact_gaussian R n l).
Local Notation avg := (@aer_contact_average R n Ga).
Local Notation W u := (avg mu (y,u)).
Local Notation nu := (@aer_localisation_background R n l delta Z j T).
Local Notation A0 := (@aer_contact_combination R Z (place N) (place H)
  (place P) (place Q) (place F) q C0 (J t)).
Local Notation U := (fun z u => A0 (fun w0 => Ga (z-j w0,u))).
Local Notation act := (@aer_contact_combination R V N H P Q F q C0 (J t)).
Local Notation test := (@aer_inward_signed_weight R V).
Local Notation price := (fun z : X => fine (b (cb z (4*mesh s)%R))+delta*(mesh s)^+n).
Local Notation bill u := (D1*u^+n*env ((2*i)%N).+2 u).
Local Notation path z :=
  (forall z0 u, mesh s <= u <= r ->
    cb z0 (4*u) `<=` (D `&` cb z (8*u)) ->
    (b (cb z0 (4*u)%R) <= (bill u)%:E)%E).
Hypotheses (p2lo : 2 <= p) (t4 : 40 <= t) (big : 402 <= L t)
  (poly : (L t)^+201 <= b0) (bt : b0 <= t)
  (size : 16+J1*(20* p+7) <= L t) (large : p+1 <= L t)
  (dt : 4*(2+n%:R+1+1) <= t)
  (cn : 0 <= C) (ct : 32*C <= L t) (kp : 0 < k) (high : (2+p+1)/k <= L t)
  (gn : 0 <= gamma) (small : gamma <= E (-(k*t)))
  (jn : 0 <= J0) (dn : 0 <= D0) (thick : 16*((C+J0*D0)*z0*5) <= L t)
  (ok : 16*(1*z0*5) <= L t) (wide : 16*((1+(C0+3))*z0*5) <= L t)
  (c1 : 1 <= C0) (c0 : 0 <= J t <= 1)
  (an : 0 <= A) (jp : 0 <= J1) (dc : 0 <= D1 <= t)
  (gain : 4* p*n%:R+1 <= J1) (growth : 4*n%:R+1 <= J1) (norm : 2^+n*2 <= coeff*D1)
  (idx : (i <= depth)%N) (r1 : r <= 1) (lo : bottom/t^+2 <= r)
  (bound : (b D <= (D1*r^+n * env (2*i) r)%:E)%E).

(** Source for [visit_enlargement]: blueprint eq:ct:child-contact-bound.
    The enlarged cell stays inside the parent. *)
Local Lemma visit_enlargement : 2+1 <= (4:R).
Proof. by lra. Qed.

(** Source for [aer_separation_visit_point]: blueprint
    eq:ct:child-contact-bound, eq:ct:nearhit-scalar and
    eq:ct:nearhit-bank. At the first time use the bound
    on each descendant. At every later time use only
    the scalar comparison on the new mesh. *)
Theorem aer_separation_visit_point (B h0 : R) (h : measure) (w0 : X -> line) :
  @aer_separation_chart_rule R n C0 cs B h0 -> h0 <= L t ->
  bottom <= s <= top -> mdist l0 y <= r ->
  aer_chart_cutoff (y-d) D r f eta df -> (forall z, eta z <= D0/r) ->
  (forall z, mdist (y-d) z <= r -> f z = 1) ->
  (forall u, 0 < u -> avg nu (y,u) = W u+delta) ->
  @aer_contact_finite_measure R V h -> is_radon_measure h ->
  @aer_contact_local_signs R n l top e (weight w0) U nu h y s ->
  (forall u, s <= u <= top -> W u <= 2^+n*(2*env ((2*i)%N).+1 u)) ->
  (forall u, top/16 <= u <= 2*top -> W u < env ((2*i)%N).+1 u) ->
  (forall u, 0 < u <= top -> forall v0, v0 <= W top ->
    top^+2*v0 <= B/t*(u^+2*env ((2*i)%N).+1 u)) ->
  (forall z u, mdist x z <= 2*r -> bottom/t^+4 <= u -> 0 < u <= r ->
    20*u <= r -> cb z (20*u) `<=` D ->
    (b (cb z (20*u)%R) <= (bill u)%:E)%E ->
    (b (cb z u) <= A%:E * (a%:E * energy (cb z (20*u)%R)))%E) ->
  (forall u, s <= u <= top ->
    forall z, C*gamma*charge (W0 u f)+J0*charge (W0 u eta) <= z ->
    exists v0, deriv (fun v1 => v1^+2*M v1) u v0 /\ u*(2*M u-R0 P u-z) <= v0) ->
  0 <= p1 -> 0 <= p2 -> cc* p2 <= e/16 ->
  (forall z, mdist x z <= 2*r -> path z ->
    forall w1, test z (mesh s) w1 ->
    a*act w1 <= p1*price z /\ (bottom = s -> a*act w1 <= p2*price z)) ->
  [ /\ bottom < s, avg h (y,s) <= cc* p1*avg nu (y,s) &
    forall u, s <= u <= top -> u <= (L t)^+20*s -> W u < env ((2*i)%N).+1 u ].
Proof.
move=> chart h0t sr close cut cap inner background fh hr signs upper top0 energy0
  scalar variation pn qn cheap descend.
have n1 : 1 <= p := le_trans (ler1n R 2) p2lo.
have np := le_trans ler01 n1.
have t1 : 1 <= t := le_trans (ler1n R 40) t4.
have x2 : 2 <= L t by apply: le_trans _ big; rewrite ler_nat.
have [sp low guard tiny [hp room _ _ _]] :=
  @aer_separation_visit_scale R p t b0 r s p2lo t4 x2 poly sr.
have reach := @aer_separation_top_room R p t r n1 t1 (introT andP (conj (ltW rp) r1)).
have mt := @aer_contact_total_measure R V rho P Q (aer_total_measure tv) mp mq.
have rt := @aer_contact_total_radon R V rho P Q
  (aer_total_measure tv) (aer_total_radon tv) mp pr mq rq.
have [fm total mass] := @aer_separation_visit_mass R n x r a rp tau ap mt rt
  p J1 t b0 D1 i np jp t4 size poly bt idx lo dc bound.
have /andP[positive max0] := mass.
have cmp := @aer_separation_chain_mass R n x r a rp tau fm p J1 t D1.
have [_ _ one _ _] := @aer_contact_chart_action R n x r a N H rho P Q F q
  rp ap mn rn mh rh mp pr mq rq mf rf qp tv far C0 (J t) c1 c0.
have norm0 : 0 <= I (fun _ => 1) <= delta*r^+n*E (2*t) by rewrite one.
have kn := addr_ge0 (ler01 : (0:R) <= 1) (addr_ge0 (le_trans ler01 c1) (ler0n R 3)).
have dn0 := ltW (real_exponential_positive (@RealExponential.laws R) (-t)).
have tail := @aer_separation_tail R n t p delta r s (1+(C0+3)) (I (fun _ => 1))
  t1 big kn wide large dt dn0 (introT andP (conj (ltW rp) r1)) low
  (andP norm0).1 (andP norm0).2.
have un : 20*mesh s <= s.
  apply: le_trans tiny; apply: ler_peMr (mulr_ge0 (ler0n R 20) (ltW hp)) _.
  by rewrite lerDl (le_trans ler01 t1).
have child z (hit : mdist y z <= t*s) :
    forall w1, test (z-d) (mesh s) w1 ->
    a*act w1 <= p1*price (z-d) /\ (bottom = s -> a*act w1 <= p2*price (z-d)).
  have [near _ _] := @aer_separation_cell_room R n x r y z t s (mesh s)
    hp un guard close hit.
  apply: (descend (z-d) near)=> z1 u /andP[hu ur] sub.
  exact ((cmp s (2*i)%N y t4 (andP dc).1 gain growth sp norm total upper
    z hit u hu ur).2 z1 sub).
refine (chart p t J1 r s ((2*i)%N).+1 x y a q N H rho P Q F h
  mn rn mh rh w0 f bottom p1 p2 p2lo t4 h0t (le_trans poly bt) jp rp sp
  (andP sr).2 reach ap qp tv mp pr mq rq mf rf far max0 close cf fr inner off
  background fh hr signs _ upper top0 energy0 (andP sr).1 pn qn cheap tail _ _).
- move=> u su.
  have range := introT andP (conj (le_trans (andP sr).1 (andP su).1) (andP su).2).
  have [up _ guard0 mesh0 [mp0 mr _ fixed _]] :=
    @aer_separation_visit_scale R p t b0 r u p2lo t4 x2 poly range.
  have ur : mesh u <= r := le_trans (ler_peMl (ltW mp0) (ler1n R 2)) mr.
  have fit : 20*mesh u <= r.
    have un0 : 20*mesh u <= u.
      apply: le_trans mesh0; apply: ler_peMr (mulr_ge0 (ler0n R 20) (ltW mp0)) _.
      by rewrite lerDl (le_trans ler01 t1).
    have nn := mulr_ge0 (le_trans ler01 t1) (ltW up).
    apply: le_trans un0 _; apply: le_trans _ guard0; by rewrite lerDr.
  have sub z (hz : mdist x z <= 2*r) : cb z (20*mesh u) `<=` D.
    move=> z1 edge; apply: (le_trans (metric_triangle x z z1)).
    apply: (le_trans (lerD hz edge)); apply: le_trans (lerD (lexx _) fit) _.
    by move: (ler_wpM2r (ltW rp) visit_enlargement); rewrite mulrDl mul1r.
  have above v1 (uv : u <= v1 <= top) :=
    upper v1 (introT andP (conj (le_trans (andP su).1 (andP uv).1) (andP uv).2)).
  have supply z (hit : mdist y z <= t*u) :=
    (cmp u (2*i)%N y t4 (andP dc).1 gain growth up norm total above
      z hit (mesh u) (lexx _) ur).1.
  exact (@aer_separation_visit_bounds R n x r a N H rho P Q F q rp ap mn rn
    mh rh mp pr mq rq mf rf tv y f cf fr off t p k gamma C J0 D0 u eta df
    b0 A (bill (mesh u)) p2lo t4 big poly cn ct kp high gn small jn dn thick
    ok large dt r1 range norm0 close cut cap inner an supply
    (fun z hz => scalar z (mesh u) hz fixed (introT andP (conj mp0 ur)) fit (sub z hz)) (variation u su)).
- by move=> z hz w1 wt; exact (child z hz w1 wt).1.
by move=> eqn z hz w1 wt; exact ((child z hz w1 wt).2 eqn).
Qed.
End SeparationVisitPoint.
