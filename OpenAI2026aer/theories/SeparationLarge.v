(** OpenAI (2026), Proposition 4.3. The large balls in
    the descending induction. *)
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
  ContactCombination ContactMassOrder ContactPlacement ContactLargeNode
  InwardSignedWeight ContactChartApplication SeparationChild.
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

Section SeparationLarge.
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

Local Notation cc := (@aer_child_constant R n 20).
Local Notation test := (@aer_inward_signed_weight R V).

(** Source for [aer_separation_large_rule]: blueprint
    eq:ct:node-conclusion. The mass and action on a node\n    carry the same factor u. *)
Definition aer_separation_large_rule (D C B H : R) :=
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
      0 < r -> test x0 r w0 -> forall p, 0 <= p ->
      let w := shift x0 r w0 in
      let g := @aer_contact_placed_measure R n x0 r u in
      let A := @aer_contact_combination R (Z l)
        (g proj) (g ref) (g tilt) (g cost) (g far) q0 C c in
      let tau := g (total var tilt cost) in
      let mu := measure_pushforward (j l) tau in
      let nu := background l d tau in
      let U := fun (x : X) (s : R) => A (fun z => G l (x-j l z,s)) in
      let budget := fine mass+d*r^+n in
      (forall (h : measure) (x : X) (s : R),
        @aer_contact_finite_measure R V h -> is_radon_measure h ->
        (forall t, 0 < t -> F l nu (x,t) = F l mu (x,t)+d) ->
        (forall t, rho/16 <= t <= 2*rho -> F l mu (x,t) < e t) ->
        (forall v, 0 < v <= rho -> forall u0, u0 <= F l mu (x,rho) ->
          rho^+2*u0 <= B/T * (v^+2 * e v)) ->
        (forall t, s <= t <= rho -> F l mu (x,t) <= 2^+n * (2*e t)) ->
        a <= s <= rho -> mdist (centre l) x <= r ->
        signs l rho eta w U nu h x s ->
        [ /\ a < s, F l h (x,s) <= cc * p * F l nu (x,s) &
          forall v, s <= v <= rho -> v <= (L T)^+20*s -> F l mu (x,v) < e v ]) ->
      exists v, v <= (2+16^+n-1)*budget /\
        (0 < u*signed proj ref tilt cost far q0 C c w0 - eta*v ->
             u*signed proj ref tilt cost far q0 C c w0 - eta*v <= p*budget/2).

(** Source for [aer_separation_large]: blueprint eq:ct:node-conclusion
    and eq:ct:child-contact-bound. The contact calculation only
    needs the estimates at points of the projected measure. On
    the boundary of the stopping region the envelope bounds
    hold on the whole interval above the point. *)
Theorem aer_separation_large (D C : R) :
    0 < D -> 1 <= C ->
    exists B H : R, 0 < B /\ 0 < H /\
    aer_separation_large_rule D C B H.
Proof.
move=> dp c1.
have cn := @aer_child_constant_positive R n 20 (ltac:(by lra)).
have [B [H [bp [hp apply0]]]] := @aer_contact_chart_application R n D C cc dp c1 cn.
exists B,H; split=> //; split=> //.
move=> J N T b r i l d a rho eta e n2 t1 large growth size poly bt level r1 high.
move=> x0 u q0 c proj ref var tilt cost far mn rn mh rh w0 up qp range.
move=> tv mt rt mc rc mf rf sub mass bound rp [wr wl wz] p pp.
move=> w g A tau mu nu U budget accept.
have lip x y : `|w0 y-w0 x| <= mdist x y / r.
  by rewrite ler_pdivlMr // distrC; exact (wl x y).
have zero x (gt : r < mdist x0 x) := wz x (ltW gt).
have [amount [identity contact]] := apply0 J N T b r i n2 t1 large growth size
  poly bt level r1 high x0 u q0 c proj ref var tilt cost far mn rn mh rh w0
  up qp range tv mt rt mc rc mf rf sub bound wr lip zero.
exists (fine (nu setT)); split.
- by rewrite (_ : 2+16^+n-1 = 1+16^+n) //; ring.
move=> pos.
destruct (contact pos) as [k [t [z [h conclusion]]]].
pose q j0 := Q l mu (t j0) (e (t j0)).
pose W := @aer_contact_mesh R V [the finType of 'I_k] a t q z.
have [mesh [_ [domain [strict [energy [upper [fh [hr [_ [_ [_ finish]]]]]]]]]]] :=
  conclusion.
apply: (finish p pp)=> x s _ bd signs0 near _.
have sr := @aer_contact_boundary_range R V a rho W domain x s bd.
have [above price exclusion] := accept h x s fh hr (identity x)
  (fun t0 ht => strict t0 ht x) (fun v hv => energy v hv x)
  (upper x s (proj1 bd)) sr near signs0.
split; first exact above.
split; first exact price.
move=> j0 /andP[lo hi].
have dyadic0 := (andP (@aer_contact_dyadic_range R a rho k t mesh j0)).2.
exact (exclusion (t j0) (introT andP (conj lo dyadic0)) hi).
Qed.
End SeparationLarge.
