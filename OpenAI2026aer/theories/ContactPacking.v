(** OpenAI (2026), proof of Proposition 4.3.
    Gaussian estimate on a disjoint family in one scale
    interval. *)
From mathcomp Require Import finmap.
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
From Federer Require Import NonnegativeSumProduct MeasureFiniteSimpleComparison PartialFunctionUP
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume.
From OpenAI2026aer Require Import ContactNormalisation ContactIntegrals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Packing.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation G s := (@aer_gaussian R V 0 s n).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation lattice := {ffun 'I_n -> int}.
Local Notation ball := (@metric_closed_ball R V).
Variable l : R.
Local Notation v := (@aer_contact_lattice_vector R n l).
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation measure := (set X -> \bar R).
Local Notation F := (@aer_contact_average R n K).
Local Notation vol := (@euclidean_unit_ball_volume R n).
Local Notation cell := (@aer_contact_cell R n l).
Local Notation M := (@euclidean_lebesgue_measure R n).
Local Notation L := (measure_restrict M cell).

(** Source for [aer_contact_packing_constant]: blueprint eq:ct:bad-total.
    Comparison with one Gaussian on the whole scale
    interval costs a dimensional constant. *)
Definition aer_contact_packing_constant := E 1 * 4^+n / vol.
Local Notation C := aer_contact_packing_constant.

(** Source for [aer_contact_packing_positive]: blueprint eq:ct:bad-total. *)
Lemma aer_contact_packing_positive : 0 < C.
Proof.
exact (divr_gt0 (mulr_gt0 (real_exponential_positive laws 1)
  (exprn_gt0 n (ltr0n R 4))) (@euclidean_unit_ball_volumeE R n).2).
Qed.

(** Source for [aer_contact_kernel_even]: blueprint ct:new-periodised.
    Negating the lattice indices interchanges the arguments
    in the convolution kernel. *)
Lemma aer_contact_kernel_even (u : X) (s : R) :
    0 < s -> K (-u,s) = K (u,s).
Proof.
move=> sp.
pose neg (z : lattice) : lattice := [ffun j => -z j].
have inv z : neg (neg z) = z by apply/ffunP=> j; rewrite /neg !ffunE opprK.
have all : neg @` setT = setT.
  by apply/seteqP; split=> // z _; exists (neg z); last exact: inv.
have pos z (_ : @setT lattice z) : (0 <= (G s (u+v (neg z)))%:E)%E.
  rewrite lee_fin; exact (ltW (@aer_gaussian_positive R V 0 s n sp _)).
have sum := @nonnegative_sum_injective_image R [the choiceType of lattice]
  [the choiceType of lattice] setT neg (fun z => (G s (u+v z))%:E)
  (fun z w _ _ e => can_inj inv e) pos.
rewrite all in sum.
rewrite /K /aer_contact_gaussian /aer_contact_gaussian_sum /= sum.
congr (fine _); apply: nonnegative_sum_ext=> z _.
rewrite /neg aer_contact_lattice_negate /aer_gaussian !inner_metric_distanceE
  !sub0r !inner_normN.
by rewrite -[u - v z]opprK [-(u - v z)]opprB inner_normN addrC.
Qed.

Hypothesis lp : 0 < l.
Let fl := @aer_contact_cell_finite R n l lp.
Let ml := aer_contact_is_measure fl.
Variable a : R.
Hypothesis ap : 0 < a.
Let t := 8*a.
Let factor := E 1 * 4^+n.

Local Lemma comparison (x z y : X) (s : R) :
    a <= s <= 2*a -> ball x s z ->
    K (x-y,2*s) <= factor * K (y-z,t).
Proof.
move=> /andP[lo hi] near.
have sp := lt_le_trans ap lo.
have tp : 0 < t by move: ap; rewrite /t; lra.
have ep : 0 < 2*s by lra.
have move : mdist (x-y) (z-y) <= 2*s.
  rewrite inner_metric_distanceE opprD addrACA subrr addr0
    -inner_metric_distanceE.
  exact (le_trans near (ltac:(by lra) : s <= 2*s)).
have wide : 2*(2*s) <= t by rewrite /t; lra.
have le : t/(2*s) <= 4 by rewrite ler_pdivrMr // /t; lra.
have pow := lerXn2r n (divr_ge0 (ltW tp) (ltW ep)) (ler0n R 4) le.
have ge := ltW (@aer_contact_gaussian_positive R n l (y-z) t lp tp).
have h := @aer_contact_kernel_move R n l lp _ _ _ _ ep wide move.
rewrite -[z-y]opprB (@aer_contact_kernel_even _ _ tp) in h.
exact (le_trans h (ler_wpM2r ge
  (ler_wpM2l (ltW (real_exponential_positive laws 1)) pow))).
Qed.

Variable I : choiceType.
Variable A : {fset I}.
Variable x : I -> X.
Variable s : I -> R.
Let B i := ball (x i) (s i).
Hypothesis range : forall i, i \in A -> a <= s i <= 2*a.
Hypothesis inside : forall i, i \in A -> B i `<=` cell.
Hypothesis disjoint : forall i j, i \in A -> j \in A -> i != j ->
  forall z, B i z -> B j z -> False.

(** Source for [aer_contact_packing]: blueprint eq:ct:bad-total.
    Integrate a single Gaussian over the original balls.
    Its integral over the whole fundamental cell is one.
    This bounds the sum over all translates at once. *)
Theorem aer_contact_packing y :
    \sum_(i <- A) (s i)^+n * K (x i-y,2*s i) <= C.
Proof.
have tp : 0 < t by move: ap; rewrite /t; lra.
have fp : 0 < factor := mulr_gt0 (real_exponential_positive laws 1)
  (exprn_gt0 n (ltr0n R 4)).
have sp i (hi : i \in A) := lt_le_trans ap (andP (@range i hi)).1.
have meas i (_ : i \in A) : measure_measurable L (B i).
  apply: (@aer_contact_borel_sets R V _ fl).
  apply: closed_borel_set; exact: metric_closed_ball_closed.
pose g z := factor * K (y-z,t).
pose c i := K (x i-y,2*s i).
have pos i (hi : i \in A) : 0 < c i :=
  @aer_contact_gaussian_positive R n l _ _ lp (mulr_gt0 (ltr0n R 2) (sp i hi)).
have gi := @real_total_integral_scale R X _ ml _ _ factor
  (@aer_contact_normalisation_integral R n l lp y t tp).
rewrite mulr1 in gi.
have cmp i (hi : i \in A) z (bz : B i z) : c i <= g z :=
  @comparison (x i) z y (s i) (@range i hi) bz.
have gp z : 0 <= g z :=
  ltW (mulr_gt0 fp (@aer_contact_gaussian_positive R n l _ _ lp tp)).
have sub i (hi : i \in A) z (bz : B i z) :
    exists w, partial_function_graph (real_total_integrand g) z w /\
      ((c i)%:E <= w)%E.
  exists (g z)%:E; split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin; exact (cmp i hi z bz).
have bound := @measure_finite_simple_lower_bound R X I L ml A B c
  (real_total_integrand g) factor%:E meas disjoint pos sub
  (@real_total_nonnegative_almost R X L ml g gp) gi.
have eq : (\sum_(i <- A) (c i)%:E * L (B i))%E =
    (vol * \sum_(i <- A) (s i)^+n * c i)%:E.
  rewrite mulr_sumr -sumEFin !big_seq; apply: eq_bigr=> i hi.
  have e : cell `&` B i = B i.
    apply/seteqP; split; first by move=> z [_ bz].
    by move=> z bz; split=> //; exact (@inside i hi z bz).
  rewrite /L /measure_restrict e /B
    (@euclidean_closed_ball_normalized_volume R n (x i) (s i) (ltW (sp i hi)))
    -EFinM.
  congr (_%:E); ring.
rewrite eq lee_fin mulrC in bound.
by rewrite /C ler_pdivlMr //; last exact (@euclidean_unit_ball_volumeE R n).2.
Qed.

(** Source for [aer_contact_packing_average]: blueprint eq:ct:bad-total.
    Integrate the estimate on finite families against the
    background measure before taking the supremum of
    finite subsums. *)
Theorem aer_contact_packing_average (nu : measure) :
    @aer_contact_finite_measure R V nu ->
    \sum_(i <- A) (s i)^+n * F nu (x i,2*s i) <= C*fine (nu setT).
Proof.
move=> fn; have mn := aer_contact_is_measure fn.
pose f i y := (s i)^+n*K (x i-y,2*s i).
pose c i := (s i)^+n*F nu (x i,2*s i).
have integ i (hi : i \in A) :
    is_measure_integral nu (real_total_integrand (f i)) (c i)%:E.
  have sp := lt_le_trans ap (andP (@range i hi)).1.
  exact (@real_total_integral_scale R X _ mn _ _ _
    (@aer_contact_gaussian_integral R n l lp nu _ _ fn
      (mulr_gt0 (ltr0n R 2) sp))).
have sum := @aer_contact_integral_sum R V nu fn I f c A integ.
have one := @constant_integral R X nu mn (aer_contact_finite fn) C.
exact (@real_total_integral_le R X nu mn _ _ _ _ sum one aer_contact_packing).
Qed.
End Packing.
