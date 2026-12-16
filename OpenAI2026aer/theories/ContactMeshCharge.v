(** OpenAI (2026), proof of Proposition 4.3.
    Apply the contact construction to a mesh with thresholds
    chosen for the fixed node measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  MeasureRestriction TopologicalBorel RealTotalCharacteristicBounds.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactTransfer ContactBorelSource ContactMeasure
  ContactRoom ContactGaussianComparison ContactThreshold.
From Federer Require Import CompactMetricSubset TopologicalProductMaps.
From OpenAI2026aer Require Import ContactAction ContactConvolution ContactHeat
  ContactBorel ContactOscillation.
From OpenAI2026aer Require Import ContactDomain ContactTests ContactDyadic
  ContactMesh ContactEvent ContactRemote.
From Federer Require Import RadonMeasureUP MeasureSupport.
From OpenAI2026aer Require Import ContactThresholdRates ContactEnvelope
  ContactCharge ContactCentres ContactSolution ContactVisits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section MeshCharge.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation measure := (set X -> \bar R).
Local Notation C := (@aer_contact_oscillation_constant R n).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation Q := (@aer_contact_stopping_test R n).
Local Notation avg l := (@aer_contact_average R n (@aer_contact_gaussian R n l)).
Local Notation cube := (@aer_contact_cube R n).
Local Notation room := (@aer_contact_room R n).

(** Source for [aer_contact_mesh_charge]: blueprint eq:ct:stopping-q,
    eq:ct:child-contact-bound, eq:ct:remote-side, eq:ct:good-total
    and eq:ct:bad-total. Fix the tests and choose the thresholds
    before the signed source is compared with its projection.
    The estimate reduces the node inequality to the child
    bound and exclusion of nearby obstructions. *)
Theorem aer_contact_mesh_charge :
    exists D : R, 0 < D /\
    forall (l a rho J A : R) (k : nat) (t : 'I_k -> R)
      (e : R -> R) (tau nu : measure),
    0 < l -> 0 < a -> a < rho -> 224 <= J -> C*2 <= J ->
    0 <= A -> k%:R <= A*E J ->
    @aer_contact_dyadic R a rho k t ->
    (forall u, 0 < u -> 0 < e u) ->
    (forall u w, 0 < u -> u <= w -> e w <= e u) ->
    @aer_contact_finite_measure R V tau ->
    @aer_contact_finite_measure R V nu -> nu (~` cube l) = 0%E ->
    (forall i, rho < 2 * t i -> forall x, avg l tau (x,2 * t i) <= 2*e (2 * t i)) ->
    let q := fun i => Q l tau (t i) (e (t i)) in
    exists b : 'I_k -> R,
      let W := @aer_contact_mesh R V [the finType of 'I_k] a t q b in
      (forall i, 1 <= b i <= 2) /\
      @aer_contact_domain R V a rho W /\
      @aer_contact_periodic_domain R n l W /\
      forall (S : set X) (m : R) (P : measure -> X -> R -> Prop),
      @aer_contact_visits R n W S m P ->
      exists h : measure, @aer_contact_finite_measure R V h /\
        is_radon_measure h /\ h setT = m%:E /\ measure_support h `<=` S /\
        (forall x, measure_support h x -> exists s,
          @aer_contact_boundary R V W (x,s) /\ P h x s) /\
        forall p : R, 0 <= p ->
        (forall x s, measure_support h x ->
          @aer_contact_boundary R V W (x,s) -> P h x s ->
          a < s /\ room l x (J*s) /\
          avg l h (x,s) <= p*avg l nu (x,s) /\
          forall i, s <= t i <= J^+20*s -> avg l tau (x,t i) < e (t i)) ->
        m <= D * p*((1+2*A)*(J^+13)^-1)*fine (nu setT).
Proof.
have [D [dpos charge]] := @aer_contact_charge R n.
exists D; split=> // l a rho J A k t e tau nu lp ap ar large big
  pa count mesh pos down ft fn null top q.
have j1 : 1 <= J by lra.
have jp := lt_le_trans ltr01 j1.
have tp i := lt_le_trans ap (andP (@aer_contact_dyadic_range R a rho k t mesh i)).1.
have cq i : continuous (q i) :=
  @aer_contact_stopping_continuous R n l tau lp ft (t i) (tp i) (e (t i)).
have [d [N [gap [span gain]]]] :=
  @aer_contact_threshold_grid R J (ltac:(by lra)).
have dp : 0 <= (J^+15)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
have rp : 0 <= (J^+13)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
have ep := ltW (real_exponential_positive laws (-(J^+2/16))).
have [b [chosen cost]] := @aer_contact_thresholds R V k q (J^+15)^-1 cq nu fn
  d (J^+13)^-1 (E (-(J^+2/16))) N dp gap span rp ep gain.
pose W := @aer_contact_mesh R V [the finType of 'I_k] a t q b.
have [dom period] := @aer_contact_stopping_domain R n l a rho k t e tau b
  lp ft ap ar mesh.
exists b; split; first exact chosen.
split; first exact dom.
split; first exact period.
move=> S m P [h [fh [hr [mass [supp centres]]]]].
exists h; split; first exact fh.
split; first exact hr.
split; first exact mass.
split; first exact supp.
split; first exact centres.
move=> p pp local.
pose U := @aer_contact_event R V k q (J^+15)^-1 b.
have assign : @aer_contact_assignment R n l h nu J p rho U k t.
  move=> x hx; have [s [bd atx]] := centres x hx.
  have limits := @aer_contact_boundary_range R V a rho W dom x s bd.
  have [i /andP[lo hi]] := @aer_contact_dyadic_cover R a rho k t mesh s limits.
  have [above [space [test exclude]]] := local x s hx bd atx.
  exists i,s; split; first by rewrite lo (ltW hi).
  split; first exact (andP limits).2.
  split; first exact space.
  split; first exact test.
  exact (@aer_contact_stopping_ball R n l a rho k t e tau b lp ft ap mesh
    pos down top chosen J x s j1 big above bd exclude).
have r0 := addr_ge0 rp (mulr_ge0 (ler0n R k) ep).
have bound := charge l h nu J p rho U k t _ lp fh hr fn null j1 pp
  (lt_trans ap ar) tp assign r0 cost.
rewrite mass /= in bound.
have small := @aer_contact_threshold_cost R A J k k pa large count count.
apply: (le_trans bound); apply: ler_wpM2r;
  first exact (fine_ge0 (measure_nonnegative (aer_contact_is_measure fn) _)).
exact (ler_wpM2l (mulr_ge0 (ltW dpos) pp) small).
Qed.
End MeshCharge.
