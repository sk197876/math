(** OpenAI (2026), proof of Proposition 4.3.
    Apply the charging argument to the physical chart.
    The weight and kernels in the contact tests are in
    coordinates centred in a cube of side length 16r. *)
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
  TotalVariation ContactNodeCharge ContactLocalNode ContactTopDensity
  ContactGrowth ContactNodeMass ContactMesh ContactDyadic ContactTests
  SeparationDepth SeparationEnvelope MassVariation ContactChart
  ContactCombination ContactMassOrder ContactPlacement ContactLargeNode.
From Federer Require Import NormMetricScaleContinuity.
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

Section ChartApplication.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation measure := (set X -> \bar R).
Local Notation G := (@aer_contact_gaussian R n).
Local Notation F l := (@aer_contact_average R n (G l)).
Local Notation S := (@aer_contact_cube R n).
Local Notation Z l := [the metricType R of (@metric_subset R V (S l))].
Local Notation j l := (fun z : Z l => (val z : X)).
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation centre := (@aer_contact_midpoint R n).
Local Notation background l d :=
  (@aer_localisation_background R n l d (Z l) (j l)).
Local Notation signs := (@aer_contact_local_signs R n).
Local Notation Q := (@aer_contact_stopping_test R n).
Local Notation env := (@aer_separation_envelope R).
Local Notation floorR := (@aer_separation_bottom R).
Local Notation depth := (@aer_separation_depth R).
Local Notation room := (@aer_contact_room R n).

Local Notation shift := (@aer_contact_placed_weight R n).
Local Notation total := (@aer_contact_total R V).
Local Notation signed := (@aer_contact_combination R V).
Local Notation ball := (@metric_closed_ball R V).

(** Source for [aer_contact_chart_application]: blueprint
    eq:ct:node-hypotheses, eq:ct:stopping-q, eq:ct:contact-envelope
    and eq:ct:node-conclusion. The physical quantities in the
    mass hypothesis and in the final bound carry the common
    factor u. The remaining comparisons take place on the
    support of the translated contact measure. *)
Theorem aer_contact_chart_application (D C C0 : R) :
    0 < D -> 1 <= C -> 0 <= C0 ->
    exists B H : R, 0 < B /\ 0 < H /\
    forall (J N T b r : R) (i : nat),
      let l := 16*r in let d := E (-T) in
      let a := floorR b T in let rho := r/pow T (4*N) in
      let eta := pow T (-N) in let e := env J T ((2*i)%N).+1 in
      2 <= N -> 1 <= T -> H <= L T -> 4*N*n%:R+1 <= J ->
      16+J*(20*N+7) <= L T -> (L T)^+201 <= b -> b <= T ->
      (i <= depth N T)%N -> r <= 1 -> pow T (10*N) * a < r ->
      forall (x0 : X) (u q0 c : R) (proj ref var tilt cost far : measure)
        (mn : is_measure proj) (rn : is_radon_measure proj)
        (mh : is_measure ref) (rh : is_radon_measure ref) (w0 : X -> line),
      0 < u -> 0 <= q0 -> 0 <= c <= 1 ->
      aer_total_variation (aer_mass_action mn rn mh rh q0) var ->
      is_measure tilt -> is_radon_measure tilt ->
      is_measure cost -> is_radon_measure cost ->
      is_measure far -> is_radon_measure far ->
      (forall Y, (far Y <= tilt Y)%E) ->
      let mass := (u%:E * total var tilt cost (ball x0 (4*r)%R))%E in
      (mass <= (D*r^+n * env J T (2*i) r)%:E)%E ->
      (forall x, 0 <= w0 x <= 1) ->
      (forall x y, `|w0 y-w0 x| <= mdist x y / r) ->
      (forall x, r < mdist x0 x -> w0 x = 0) ->
      let w := shift x0 r w0 in
      let g := @aer_contact_placed_measure R n x0 r u in
      let A := @aer_contact_combination R (Z l)
        (g proj) (g ref) (g tilt) (g cost) (g far) q0 C c in
      let tau := g (total var tilt cost) in
      let mu := measure_pushforward (j l) tau in
      let nu := background l d tau in
      let U := fun (x : X) (s : R) => A (fun z => G l (x-j l z,s)) in
      let budget := fine mass+d*r^+n in
      let m := u*signed proj ref tilt cost far q0 C c w0 - eta*fine (nu setT) in
      fine (nu setT) <= (1+16^+n)*budget /\
      (forall x s, 0 < s -> F l nu (x,s) = F l mu (x,s)+d) /\
      (0 < m ->
      exists k (t : 'I_k -> R) (z : 'I_k -> R) (h : measure),
        let q := fun j0 => Q l mu (t j0) (e (t j0)) in
        let W := @aer_contact_mesh R V [the finType of 'I_k] a t q z in
        @aer_contact_dyadic R a rho k t /\
        (forall j0, 1 <= z j0 <= 2) /\
        @aer_contact_domain R V a rho W /\
        (forall s, rho/16 <= s <= 2*rho -> forall x, F l mu (x,s) < e s) /\
        (forall v, 0 < v <= rho -> forall x u, u <= F l mu (x,rho) ->
          rho^+2*u <= B/T * (v^+2 * e v)) /\
        (forall x s, W (x,s) -> forall v, s <= v <= rho ->
          F l mu (x,v) <= 2^+n * (2*e v)) /\
        @aer_contact_finite_measure R V h /\ is_radon_measure h /\
        h setT = m%:E /\ measure_support h `<=` S l /\
        (forall x, measure_support h x -> exists s,
          @aer_contact_boundary R V W (x,s) /\
          signs l rho eta w U nu h x s) /\
        forall p : R, 0 <= p ->
        (forall x s, measure_support h x ->
          @aer_contact_boundary R V W (x,s) ->
          signs l rho eta w U nu h x s ->
          mdist (centre l) x <= r -> room l x (L T*s) ->
          a < s /\ F l h (x,s) <= C0 * p * F l nu (x,s) /\
          forall j0, s <= t j0 <= (L T)^+20*s -> F l mu (x,t j0) < e (t j0)) ->
        m <= p*budget/2).
Proof.
move=> dp cp c0.
have kp : 0 <= C+3 by lra.
destruct (@aer_contact_large_node R n D (C+3) C0 dp kp c0)
  as [B [H [bp [hp node]]]].
exists B,H; split; first exact bp.
split; first exact hp.
move=> J N T b r i l d a rho eta e n2 t1 large choiceJ size poly bt level r1 high
  x0 u q0 c proj ref var tilt cost far mn rn mh rh w0 up qp small tv
  mp pr mq rq mf rf sub mass bound values lip off w g A tau mu nu U budget m.
have tp := lt_le_trans ltr01 t1.
have start : 0 < a := real_exponential_positive laws _.
have rp := lt_trans (mulr_gt0 (real_power_strictly_positive (10*N) tp) start) high.
have mr := aer_total_measure tv.
have rr := aer_total_radon tv.
have order := @aer_contact_mass_variation_order R V proj ref var q0 mn rn mh rh qp tv.
have [mt [rt [amount [da [variation [av dom]]]]]] :=
  @aer_contact_chart_source R n x0 r u proj ref var tilt cost far q0 C c
    rp up mn rn mh rh mr rr mp pr mq rq mf rf qp order cp small sub.
have [range' [slope support]] :=
  @aer_contact_placed_weight_bounds R n x0 r w0 values lip off.
have cw : continuous w0.
  have ip : 0 <= r^-1 by rewrite invr_ge0 ltW.
  apply: (@metric_fixed_lipschitz_continuous R V line w0 _ ip)=> x y.
  by rewrite real_line_metric_distanceE distrC mulrC; exact (lip x y).
have zero y : ~ ball x0 (4*r) y -> w0 y = 0.
  rewrite /metric_closed_ball /= => /negP; rewrite -ltNge=> far'.
  have wider : r < 4*r by rewrite ltr_pMl // ltr1n.
  exact (off _ (lt_trans wider far')).
have agree := @aer_contact_chart_weight R n x0 r u proj ref tilt cost far q0 C c
  rp up mn rn mh rh mp pr mq rq mf rf w0 cw zero.
have hi : (tau setT <= (D*r^+n * env J T (2*i) r)%:E)%E.
  by rewrite /tau /g amount.
have result := node J N T b r i n2 t1 large choiceJ size poly bt level r1 high
  A tau variation w da mt rt av dom hi range' slope support.
have exact_mass : tau setT = mass := amount.
have exact_weight : A (fun z => w (j l z)) =
    u*signed proj ref tilt cost far q0 C c w0 := agree.
by rewrite exact_mass exact_weight in result.
Qed.
End ChartApplication.
