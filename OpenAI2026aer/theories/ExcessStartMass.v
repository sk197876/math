(** OpenAI (2026), Lemmas 5.1 and 5.2.
    The collection of starting scales with its projected measure. *)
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
  CompactSupportFunctionUP RadonBorelRegularity BorelRegularMeasureUP
  CompactFiniteMeasurePushforward StructureEuclideanFiniteRadon.
From OpenAI2026aer Require Import ContactNodeMass ContactUniform
  ExcessCompact ExcessLocalisation ExcessLocal ContactBad ContactThreshold
  ExcessLocalMass ExcessMajorant.
From Federer Require Import EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureScaleIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessStartMass.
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
Let l := (16*1 : R).
Local Notation z0 := (centre l).
Local Notation J := (j l).
Local Notation vol := (@euclidean_unit_ball_volume R n).
Local Notation B := (@aer_contact_ball_constant R n).
Local Notation M := (@euclidean_lebesgue_measure R n).
Local Notation avg := (@aer_contact_average R n (G l)).

(** Source for [aer_excess_start_mass]: blueprint ex:new-path and
    eq:ex:threshold-control. The first scale is a lower
    limit of integration and the second is a hit. The
    estimate up to twice the upper endpoint will also
    bound the differentiated Gaussian tails. *)
Theorem aer_excess_start_mass (K : R) : 0 < K ->
    exists L N c : R, 0 < L /\ 0 < N /\ 0 < c /\
    forall T eta d rho a delta h : R, 1 <= T -> 0 < eta <= 1 ->
    0 < d -> 0 < rho <= 1 -> 0 < a -> 0 < delta -> 0 < h ->
    L*h <= eta -> (rho^+n)^-1*N*d < delta ->
    rho <= c*eta^+2/T^+2 -> 2*delta <= B*a*vol ->
    forall (A : (Z l -> R) -> R) (tau variation : set (Z l) -> \bar R)
      (w : X -> line),
    is_daniell_integral (@compactly_supported_continuous_functions R (Z l)) A ->
    is_measure tau -> is_radon_measure tau -> aer_total_variation A variation ->
    (forall U, (variation U <= K%:E * tau U)%E) ->
    (tau setT <= d%:E)%E ->
    (forall x, 0 <= w x <= 1) ->
    (forall x y, `|w y-w x| <= mdist x y) ->
    (forall x, 1 < mdist z0 x -> w x = 0) ->
    let mu := measure_pushforward J tau in
    let nu := background l d tau in
    let U := fun (x : X) (s : R) => A (fun z => G l (x-J z,s)) in
    (exists D, [ /\ borel_set D,
      (forall H, H `<=` D -> (a%:E*M H <= mu H)%E) &
      forall y s, 0 < s ->
        U y s <= h*avg mu (y,s) + 2*avg (measure_restrict mu D) (y,s) ]) ->
    (4+l^+n)*eta*d < A (fun z => w (J z)) ->
    exists (h0 : set X -> \bar R) (E0 : set X),
      [ /\ @aer_contact_finite_measure R V h0, is_radon_measure h0,
        ((eta*d)%:E <= h0 E0)%E &
        forall x, E0 x -> exists s v,
        [ /\ @aer_excess_contact R n l mu delta rho w U eta nu x s v,
          mdist z0 x <= 1, avg h0 (x,s) <= K*delta &
          forall u, s <= u <= 2*rho -> avg mu (x,u) <= delta ] ].
Proof.
have gap0 : (1:R)+1 <= 4*1 by lra.
move=> pos.
have kp := ltW pos.
have lp : 0 < l by rewrite /l mulr1 ltr0n.
destruct (@aer_excess_local_mass R n) as [L [lp0 pick]].
have [N [np top]] := @aer_excess_top R n.
destruct (@aer_excess_localise R n K kp) as [c [cp act]].
exists L,N,c; split=> //; split=> //; split=> //
  T eta d rho a delta h t1 ep dp /andP[rp r1] ap high hp low small bound price
  A tau variation w da mt rt tv dom budget values lip off mu nu U [D [bd pay upper]] big.
have [ep0 _] := andP ep.
have ce := @aer_contact_cube_compact R n l.
have cz := @compact_metric_subset_whole R V (S l) ce.
have cj := @metric_subset_inclusion_continuous R V (S l).
have fm := @aer_contact_node_finite R n (Z l) J tau cz cj mt rt.
have [rm null] := @aer_excess_compact R n l tau mt rt.
have fn := @aer_background_finite R n l d (Z l) J tau lp dp cz cj mt rt.
have mass : fine (mu setT) <= d.
  rewrite -lee_fin (@aer_contact_finite_value R V mu fm setT)
    /mu /measure_pushforward preimage_setT; exact budget.
have nm := fine_ge0 (measure_nonnegative (aer_contact_is_measure fm) setT).
have nu0 : fine (nu setT) <= d+d* l^+n.
  have one := @constant_integral R (Z l) tau mt (radon_compact_finite rt cz) 1.
  rewrite mul1r in one.
  rewrite /nu (@aer_background_mass R n l d (Z l) J tau lp cz mt rt)
    (radon_valueP one) /= lerD2r.
  by rewrite /mu /measure_pushforward preimage_setT in mass.
pose m := A (fun z => w (J z)) - eta*fine (nu setT).
have pay0 := ler_pM (mulr_ge0 (ltW lp0) (ltW hp)) nm low mass.
have [mp enough] := @aer_excess_contact_reserve R n eta d
  (fine (nu setT)) (A (fun z => w (J z))) (L*h*fine (mu setT)) ep0 dp nu0 pay0 big.
have rl := le_trans r1 (ltac:(by rewrite /l mulr1 ler1n) : (1:R) <= l).
have hi := top l tau mt rt rho d delta rp budget small.
have high0 x := hi x rho (introT andP (conj (lexx rho) rl)).
have mid := @aer_contact_midpoint_room R n l 1 (ltac:(by rewrite /l !mulr1 ltr_nat)).
have near x (wx : 0 < w x) : mdist z0 x <= 1.
  by rewrite leNgt; apply/negP=> gt; rewrite (off x gt) ltxx in wx.
have room x (_ : S l x) (wx : 0 < w x) : @aer_contact_room R n l x 1.
  apply: (@aer_contact_room_subset R n l z0 x _ _ mid).
  apply: (le_trans (lerD (near x wx) (lexx _))).
  exact gap0.
have major := @aer_excess_majorant R n A tau variation mt rt tv K pos dom.
destruct (pick l mu D a delta h rho (c*eta^+2/T^+2)
  w U eta nu m (eta*d) K lp fm rm null bd ap high hp (introT andP (conj rp bound)) price pay
  high0 room upper major kp ep0 fn mp (mulr_gt0 ep0 dp) enough
  (fun s O => act T eta d t1 ep dp A tau variation w da mt rt tv dom budget
    values lip off mp s rho O)) as [h0 [E0 [fh rh mass0 hits]]].
exists h0,E0; split=> // x member.
destruct (hits x member) as [s [v [hit paid]]].
exists s,v; split=> //.
- exact (near x hit.2.2.2.1).
move=> u /andP[su ur].
case: (lerP u rho)=> le; first exact (hit.2.2.2.2.2.1 u (introT andP (conj su le))).
have ul : u <= l.
  apply: (le_trans ur); apply: (le_trans (ler_wpM2l (ler0n R 2) r1)).
  by rewrite /l !mulr1 ler_nat.
exact (ltW (hi x u (introT andP (conj (ltW le) ul)))).
Qed.
End ExcessStartMass.
