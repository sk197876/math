(** OpenAI (2026), proof of Proposition 4.3.
    Charging the projected measure on a large node. *)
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
  ContactThreshold
  SeparationDepth SeparationEnvelope.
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

Section LargeNode.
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

Local Lemma scalar (J N T b r D B c H : R) :
    0 < D -> 0 < B -> 0 < c -> 0 < H -> 2 <= N -> 1 <= T ->
    4+H+D+c^-1+B*16^+n <= L T -> 4*N*n%:R+1 <= J ->
    (L T)^+201 <= b -> r <= 1 -> pow T (10*N) * floorR b T < r ->
    let l := 16*r in let rho := r/pow T (4*N) in
    let a := floorR b T in
    H <= L T /\ 4 <= T /\ c^-1 <= T /\ B*16^+n < T /\ 0 <= D <= T /\
    1 <= N /\ 0 <= N /\ 0 <= J /\ 0 <= b /\ 0 < a /\ a < rho /\
    rho <= r /\ 0 < r /\ 2*rho <= l /\ 0 < l /\ 8*r < l.
Proof.
move=> dp bp cp hp n2 t1 large choiceJ poly r1 high l rho a.
have inv : 0 < c^-1 by rewrite invr_gt0.
have big := mulr_gt0 bp (exprn_gt0 n (ltr0n R 16)).
have tp := lt_le_trans ltr01 t1.
have tiny : L T < T.
  by have := real_exponential_tangent laws (L T);
    rewrite (real_exponential_logarithm laws tp); lra.
have threshold : H <= L T by lra.
have t4 : 4 <= T by lra.
have ct : c^-1 <= T by lra.
have price : B*16^+n < T by lra.
have dt : 0 <= D <= T by apply/andP; split; lra.
have n1 : 1 <= N by lra.
have np : 0 <= N by lra.
have jp : 0 <= J := le_trans
  (addr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 4) np) (ler0n R n)) ler01)
  choiceJ.
have log : 0 <= L T by lra.
have pos := le_trans (exprn_ge0 201 log) poly.
have [ap [ar [small _]]] := @aer_contact_scale_interval R N b T r
  np pos t1 r1 high.
have rp := lt_le_trans (lt_trans ap ar) small.
have smallR : rho <= r := small.
have period : 2*rho <= l by rewrite /l; lra.
have lp : 0 < l by rewrite /l; lra.
have size : 8*r < l by rewrite /l; lra.
exact (conj threshold (conj t4 (conj ct (conj price (conj dt
  (conj n1 (conj np (conj jp (conj pos (conj ap (conj ar (conj small
  (conj rp (conj period (conj lp size))))))))))))))).
Qed.

(** Source for [aer_contact_large_node]: blueprint eq:ct:node-hypotheses,
    eq:ct:stopping-q, eq:ct:contact-envelope and eq:ct:node-conclusion.
    Use coordinates with the centre of the node at the midpoint
    of a cube of side length sixteen times the node radius.
    The two measures and the tests are fixed before the choice
    of thresholds. The only remaining comparisons take place
    above the support of the resulting contact measure. *)
Theorem aer_contact_large_node (D K C0 : R) :
    0 < D -> 0 <= K -> 0 <= C0 ->
    exists B H : R, 0 < B /\ 0 < H /\
    forall (J N T b r : R) (i : nat),
      let l := 16*r in let d := E (-T) in
      let a := floorR b T in let rho := r/pow T (4*N) in
      let eta := pow T (-N) in let e := env J T ((2*i)%N).+1 in
      2 <= N -> 1 <= T -> H <= L T -> 4*N*n%:R+1 <= J ->
      16+J*(20*N+7) <= L T -> (L T)^+201 <= b -> b <= T ->
      (i <= depth N T)%N -> r <= 1 -> pow T (10*N) * a < r ->
      forall (A : (Z l -> R) -> R) (tau variation : set (Z l) -> \bar R)
        (w : X -> line),
      is_daniell_integral (@compactly_supported_continuous_functions R (Z l)) A ->
      is_measure tau -> is_radon_measure tau -> aer_total_variation A variation ->
      (forall U, (variation U <= K%:E * tau U)%E) ->
      (tau setT <= (D*r^+n * env J T (2*i) r)%:E)%E ->
      (forall x, 0 <= w x <= 1) ->
      (forall x y, `|w y-w x| <= mdist x y / r) ->
      (forall x, r < mdist (centre l) x -> w x = 0) ->
      let mu := measure_pushforward (j l) tau in
      let nu := background l d tau in
      let U := fun (x : X) (s : R) => A (fun z => G l (x-j l z,s)) in
      let budget := fine (tau setT)+d*r^+n in
      let m := A (fun z => w (j l z)) - eta*fine (nu setT) in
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
move=> dp kp c0.
have power := exprn_gt0 n (ltr0n R 16).
have c1 : (0 : R) <= 1+16^+n := addr_ge0 ler01 (ltW power).
destruct (@aer_contact_node_charge R n D C0 (1+16^+n) dp c0 c1)
  as [B [H [bp [hp charge]]]].
destruct (@aer_contact_local_node R n K kp) as [c [cp localise]].
pose limit := 4+H+D+c^-1+B*16^+n.
have inv : 0 < c^-1 by rewrite invr_gt0.
have big := mulr_gt0 bp power.
exists B,limit; split; first exact bp.
split; first exact (addr_gt0 (addr_gt0 (addr_gt0
  (addr_gt0 (ltr0n R 4) hp) dp) inv) big).
move=> J N T b r i l d a rho eta e n2 t1 large choiceJ size poly bt level r1 high
  A tau variation w da mt rt tv dom bound weight_bounds lip off mu nu U budget m.
destruct (@scalar J N T b r D B c H dp bp cp hp n2 t1 large choiceJ poly r1 high)
  as [threshold [t4 [ct [price [dt [n1 [np [jp [pos [ap [ar [small
    [rp [period [lp wide]]]]]]]]]]]]]]].
have tp := lt_le_trans ltr01 t1.
have dd : 0 < d := real_exponential_positive laws _.
have ce := @aer_contact_cube_compact R n l.
have cz := @compact_metric_subset_whole R V (S l) ce.
have cj := @metric_subset_inclusion_continuous R V (S l).
have fm := @aer_contact_node_finite R n (Z l) (j l) tau cz cj mt rt.
have fn := @aer_background_finite R n l d (Z l) (j l) tau lp dd cz cj mt rt.
have null := @aer_background_carried R n l d (Z l) (j l) tau mt
  (fun z => set_valP z).
have mass : fine (mu setT) <= D*r^+n * env J T (2*i) r.
  rewrite -lee_fin (@aer_contact_finite_value R V mu fm setT)
    /mu /measure_pushforward preimage_setT; exact bound.
have bud : 0 <= budget :=
  addr_ge0 (fine_ge0 (measure_nonnegative mt setT))
    (mulr_ge0 (ltW dd) (exprn_ge0 n (ltW rp))).
have amount : fine (nu setT) <= (1+16^+n)*budget.
  have h := @aer_contact_background_budget R n (Z l) (j l) tau cz mt rt
    l d lp 16 r (ltW dd) (ler0n R 16) (ltW rp) erefl.
  by rewrite /measure_pushforward preimage_setT in h.
split; first exact amount.
split.
- move=> x s sp; exact (@aer_contact_background_identity R n (Z l) (j l)
    tau cz cj mt rt l d lp x s dd sp).
move=> mp.
have idx : (2*i <= 2*depth N T + 4)%N.
  exact (leq_trans (leq_mul (leqnn 2) level) (leq_addr _ _)).
have low : a/T^+4 <= r.
  rewrite ler_pdivrMr ?exprn_gt0 //.
  exact (le_trans (le_trans (ltW ar) small) (ler_peMr (ltW rp) (exprn_ege1 4 t1))).
have growth := @aer_contact_growth R n N J b T D r (2*i)%N (tau setT)
  np jp t1 size poly bt idx low dt bound.
destruct (charge J N T b r l (2*i)%N mu nu budget n1 pos t4 choiceJ r1 high
  period price threshold fm fn null mass bud amount)
  as [k [t [z [mesh [z12 [domain [per [strict [energy [envelope accept]]]]]]]]]].
pose q j0 := Q l mu (t j0) (e (t j0)).
pose W := @aer_contact_mesh R V [the finType of 'I_k] a t q z.
have visits := localise N T r d a n2 t1 ct rp dd A tau variation w
  da mt rt tv dom growth weight_bounds lip off mp W domain per.
destruct (accept (S l) m (signs l rho eta w U nu) visits)
  as [h [fh [hr [total [supp [centres finish]]]]]].
exists k,t,z,h; split; first exact mesh.
split; first exact z12.
split; first exact domain.
split; first exact strict.
split; first exact energy.
split; first exact envelope.
split; first exact fh.
split; first exact hr.
split; first exact total.
split; first exact supp.
split; first exact centres.
move=> p pp compare.
apply: (finish p pp)=> x s hx bd info.
have near : mdist (centre l) x <= r.
  have [wx _ _] := info.
  rewrite leNgt; apply/negP=> gt; by rewrite (off x gt) ltxx in wx.
have /andP[lo hi] := @aer_contact_boundary_range R V a rho W domain x s bd.
have outer := @aer_contact_midpoint_room R n l r wide.
have space := @aer_contact_node_room R n l N T r s (centre l) x n1 t4
  (ltW rp) (ltW (lt_le_trans ap lo)) hi outer near.
have [above tests] := compare x s hx bd info near space.
by split=> //; split.
Qed.
End LargeNode.
