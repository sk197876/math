(** OpenAI (2026), proof of Proposition 4.3.
    The charge at a large node of the separation recursion. *)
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
  ContactCharge ContactCentres ContactSolution.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

From OpenAI2026aer Require Import SeparationEnvelope ContactTopDensity
  ContactTopAverage ContactParameters ContactMeshCharge ContactDiscount
  ContactVisits.

Section NodeCharge.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation measure := (set X -> \bar R).
Local Notation C := (@aer_contact_oscillation_constant R n).
Local Notation L := (@RealExponential.logarithm R).
Local Notation pow := (@real_power R).
Local Notation Q := (@aer_contact_stopping_test R n).
Local Notation avg l := (@aer_contact_average R n (@aer_contact_gaussian R n l)).
Local Notation cube := (@aer_contact_cube R n).
Local Notation room := (@aer_contact_room R n).
Local Notation env := (@aer_separation_envelope R).
Local Notation floorR := (@aer_separation_bottom R).
Local Notation A := (@aer_contact_bin_constant R).

(** Source for [aer_contact_node_charge]: blueprint eq:ct:stopping-q,
    eq:ct:contact-envelope, eq:ct:remote-side, eq:ct:child-contact-bound
    and eq:ct:node-conclusion. Choose the mesh and the thresholds
    using the two fixed node measures. The top bounds and the
    contact envelope are available before the near hits are
    excluded. The resulting bound is one half of the proposed
    child price times the budget of this node. *)
Theorem aer_contact_node_charge (D C0 C1 : R) :
    0 < D -> 0 <= C0 -> 0 <= C1 ->
    exists B H : R, 0 < B /\ 0 < H /\
    forall (J N T b r l : R) (i : nat) (tau nu : measure) (budget : R),
      let a := floorR b T in let rho := r/pow T (4*N) in
      let e := env J T i.+1 in
      1 <= N -> 0 <= b -> 4 <= T -> 4*N*n%:R+1 <= J -> r <= 1 ->
      pow T (10*N) * a < r -> 2*rho <= l ->
      B*16^+n < T -> H <= L T ->
      @aer_contact_finite_measure R V tau ->
      @aer_contact_finite_measure R V nu -> nu (~` cube l) = 0%E ->
      fine (tau setT) <= D*r^+n * env J T i r ->
      0 <= budget -> fine (nu setT) <= C1*budget ->
      exists k (t : 'I_k -> R) (z : 'I_k -> R),
        let q := fun j => Q l tau (t j) (e (t j)) in
        let W := @aer_contact_mesh R V [the finType of 'I_k] a t q z in
        @aer_contact_dyadic R a rho k t /\
        (forall j, 1 <= z j <= 2) /\
        @aer_contact_domain R V a rho W /\
        @aer_contact_periodic_domain R n l W /\
        (forall s, rho/16 <= s <= 2*rho -> forall x, avg l tau (x,s) < e s) /\
        (forall v, 0 < v <= rho -> forall x m, m <= avg l tau (x,rho) ->
          rho^+2 * m <= B/T * (v^+2 * e v)) /\
        (forall x s, W (x,s) -> forall v, s <= v <= rho ->
          avg l tau (x,v) <= 2^+n * (2*e v)) /\
        forall (S : set X) (m : R) (P : measure -> X -> R -> Prop),
        @aer_contact_visits R n W S m P ->
        exists h : measure, @aer_contact_finite_measure R V h /\
          is_radon_measure h /\ h setT = m%:E /\ measure_support h `<=` S /\
          (forall x, measure_support h x -> exists s,
            @aer_contact_boundary R V W (x,s) /\ P h x s) /\
          forall p : R, 0 <= p ->
          (forall x s, measure_support h x ->
            @aer_contact_boundary R V W (x,s) -> P h x s ->
            a < s /\ room l x (L T*s) /\
            avg l h (x,s) <= C0 * p * avg l nu (x,s) /\
            forall j, s <= t j <= (L T)^+20*s -> avg l tau (x,t j) < e (t j)) ->
          m <= p*budget/2.
Proof.
move=> dp c0 c1.
have [B [bp top]] := @aer_contact_top_average R n D dp.
have [M [mp charge]] := @aer_contact_mesh_charge R n.
have pa := ltW (@aer_contact_bin_constant_positive R).
have cp := ltW (@aer_contact_oscillation_positive R n).
have [H [hp discount]] := @aer_contact_discount R A M C0 C1 pa mp c0 c1
  (C*2) (mulr_ge0 cp (ler0n R 2)).
exists B,H; split=> //; split=> //.
move=> J N T b r l i tau nu budget a rho e n1 pos t4 growth r1 large
  period high price ft fn null mass bud amount.
have t1 : 1 <= T by lra.
have np : 0 <= N by lra.
have [ap [ar [small count]]] := @aer_contact_scale_interval R N b T r
  np pos t1 r1 large.
have rp := lt_le_trans (lt_trans ap ar) small.
have lp : 0 < l by have pr : 0 < rho := lt_trans ap ar; lra.
have [strict [twice energy]] := top J N T r l i tau n1 t4 growth rp period
  high ft mass.
have [k [t mesh]] := @aer_contact_dyadic_exists R a rho ap (ltW ar).
have upper := le_trans (@aer_contact_dyadic_count R a rho k t mesh) count.
have [low [big save]] := discount (L T) price.
have ep v (_ : 0 < v) : 0 < e v := @aer_contact_envelope_positive R J T i.+1 v.
have down := @aer_contact_envelope_antitone R J T t1 i.+1.
have test j := twice (t j) (andP (@aer_contact_dyadic_range R a rho k t mesh j)).2.
have [z [chosen [dom [per build]]]] := charge l a rho (L T) A k t e tau nu
  lp ap ar low big pa upper mesh ep down ft fn null test.
exists k,t,z; split; first exact mesh.
split; first exact chosen.
split; first exact dom.
split; first exact per.
split; first exact strict.
split; first exact energy.
split.
- move=> x s ok v sv.
  exact (@aer_contact_envelope R n l a rho k t e tau z lp ft ap mesh
    ep down test chosen x s ok v sv).
move=> S m P result.
have [h [fh [hr [total [supp [centres last]]]]]] := build S m P result.
exists h; split; first exact fh.
split; first exact hr.
split; first exact total.
split; first exact supp.
split; first exact centres.
move=> p pp local.
exact (le_trans (last (C0 * p) (mulr_ge0 c0 pp) local)
  (save p budget (fine (nu setT)) pp bud amount)).
Qed.
End NodeCharge.
