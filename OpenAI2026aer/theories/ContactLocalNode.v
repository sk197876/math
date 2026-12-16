(** OpenAI (2026), proof of Proposition 4.3.
    Localisation on a node placed at the centre of its cube. *)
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
  LocalisationBackground LocalisationConclusion ContactVisits ContactRoom
  ContactWeight ContactNodeRoom ContactParameters ContactDomain ContactBorel
  TotalVariation.
From Federer Require Import CompactMetricSubset TopologicalProductMaps
  MeasurePushforward RadonMeasureUP MeasureSupport DaniellIntegralUP
  CompactSupportFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalNode.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation Y := (metric_product V [the metricType R of line]).
Local Notation G := (@aer_contact_gaussian R n).
Local Notation S := (@aer_contact_cube R n).
Local Notation Z l := [the metricType R of (@metric_subset R V (S l))].
Local Notation j l := (fun z : Z l => (val z : X)).
Local Notation E := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation centre := (@aer_contact_midpoint R n).
Local Notation background l d :=
  (@aer_localisation_background R n l d (Z l) (j l)).
Local Notation signs := (@aer_contact_local_signs R n).

(** Source for [aer_contact_local_node]: blueprint eq:ct:localized-cumulative
    and eq:ct:stopping-q. Extend the weight periodically,
    apply Lemma 4.2 and then return to the original weight
    on the compact set of representatives. *)
Theorem aer_contact_local_node (K : R) : 0 <= K ->
    exists c : R, 0 < c /\
    forall N T r d a : R,
      let l := 16*r in let rho := r/pow T (4*N) in
      let eta := pow T (-N) in
      2 <= N -> 1 <= T -> c^-1 <= T -> 0 < r -> 0 < d ->
      forall (A : (Z l -> R) -> R) (tau variation : set (Z l) -> \bar R)
        (w : X -> line),
      is_daniell_integral (@compactly_supported_continuous_functions R (Z l)) A ->
      is_measure tau -> is_radon_measure tau -> aer_total_variation A variation ->
      (forall U, (variation U <= K%:E * tau U)%E) ->
      (tau setT <= (d*r^+n * E (2*T))%:E)%E ->
      (forall x, 0 <= w x <= 1) ->
      (forall x y, `|w y-w x| <= mdist x y / r) ->
      (forall x, r < mdist (centre l) x -> w x = 0) ->
      let nu := background l d tau in
      let U := fun (x : X) (s : R) => A (fun z => G l (x-j l z,s)) in
      let m := A (fun z => w (j l z)) - eta*fine (nu setT) in
      0 < m -> forall W : set Y,
      @aer_contact_domain R V a rho W ->
      @aer_contact_periodic_domain R n l W ->
      @aer_contact_visits R n W (S l) m (signs l rho eta w U nu).
Proof.
move=> kp.
have [c [cp job]] := @aer_localisation_conclusion R n K 2 16 kp (ltr0n R 16).
exists c; split=> // N T r d a l rho eta n2 t1 small rp dp
  A tau variation w da mt rt tv dom budget range lip off nu U m mp W domain per.
have np : 0 <= N by lra.
have ep : 0 < eta <= 1 := (@aer_contact_margin R N T np t1).1.
have size : 8*r < l by rewrite /l; lra.
have lp : 0 < l by lra.
have room := @aer_contact_midpoint_room R n l r size.
have [v [cv [same [values [period slope]]]]] :=
  @aer_contact_weight_extension R n l r (centre l) w rp size room range lip off.
have test : (fun z => v (j l z)) = (fun z => w (j l z)).
  by apply: funext=> z; exact (same _ (set_valP z)).
have mass : 0 < A (fun z => v (j l z)) - eta*fine (nu setT) by rewrite test.
have compactS := @aer_contact_cube_compact R n l.
have result := job (S l) A tau variation compactS da mt rt tv dom
  r l T eta d rp (lexx _) t1 (andP ep).1 (andP ep).2 dp budget v cv values
  period slope (@aer_contact_cover_cube R n l lp) mass a rho W domain per.
rewrite test in result.
have upper := @aer_contact_scaled_localisation R N T r c n2 t1 rp cp small.
have [h [fh [hr [total [supp visits]]]]] :=
  @aer_contact_node_localisation R n W (S l) m a rho domain compactS l
    (c*eta^+2*r/T^+2) eta v U nu upper result.
exists h; split; first exact fh.
split; first exact hr.
split; first exact total.
split; first exact supp.
move=> x hx.
have [s [bd [wx point sign]]] := visits x hx.
exists s; split; first exact bd.
split; first by rewrite -(same x (supp x hx)).
- exact point.
move=> t /andP[st tr].
exact (sign t (introT andP (conj st (le_trans tr upper)))).
Qed.
End LocalNode.
