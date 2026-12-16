(** OpenAI (2026), Proposition 4.3. The same local
    configurations are used on paths to descendants
    and on the terminal balls. *)
From mathcomp Require Import all_boot all_fingroup all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness MetricDensities MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From OpenAI2026aer Require Import DensityCount FibreEntries.

From Federer Require Import MeasureUP MeasureBasic MeasureSupport MeasureSplit MeasureFiniteUnionBound.
From OpenAI2026aer Require Import DensityEntries ListMatching FibrePermutation ConfigurationFibre.

From Federer Require Import CoveringFamilyUP.
From OpenAI2026aer Require Import NormalList SeparationOverlap SeparationChain ConfigurationRefinement.
From Federer Require Import MetricClosedBalls RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SeparationTransport SeparationAllowance SeparationMotion.
From OpenAI2026aer Require Import SeparationPropagation SeparationEnvelope SeparationDepth
  SeparationFloor SeparationBottomScale SeparationFixed SeparationLineage
  SeparationCarried SeparationBottomLists.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationSupply.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V : set L -> \bar R.
Variables (p : X -> X) (D : X -> Hom E E).
Variables (j q : nat) (g : X -> R_n R j).
Local Notation listQ := ('I_q -> R_n R j)%type.

Variable nu : set X -> \bar R.
Hypothesis mm : is_measure nu.
Local Notation maj := (aer_majority_configuration V p D g nu).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Y0 := [the metricType R of Y].
Local Notation ball := (@metric_closed_ball R Y0).
Local Notation exp := (@RealExponential.exponential R).
Variables (psi : Y -> X) (h H delta C b T a : R).
Local Notation A x u := (psi @` (@metric_open_ball R Y0 x u)).

Local Notation c := ((1:R)/16).
Local Notation log := (@RealExponential.logarithm R).
Local Notation b0 := (b+log a).
Local Notation e := (@aer_separation_tolerance R C b0 T).
Local Notation w := (exp b0*Num.sqrt (exp (-T))).
Local Notation e0 := (a*(exp (6*b)*Num.sqrt (exp (-T)))).
Local Notation depth := (@aer_separation_depth R).
Local Notation rb := (@aer_separation_bottom R).
Local Notation pow := (@real_power R).
Variables (N C0 : R) (qp : (0 < q)%N) (u : listQ).
Local Notation supp := (U `&` measure_support (@local_varifold_weight R n m U V)).
Local Notation dist v z := (aer_list_distance qp v (g z)).
Local Notation local0 v z t := (maj (A z (c*t)) v e delta).

Variables (Z : set Y) (tau : set Y -> \bar R) (a0 D0 J : R).
Local Notation env := (@aer_separation_envelope R J T).
Local Notation node :=
  (@aer_separation_node R m j q Z tau a0 D0 J b T w
    (fun z t v => local0 v z t) u).
Local Notation mass z t := ((a0%:E * tau (ball z (4*t)%R))%E).
Local Notation bottom := (rb b T).
Local Notation size :=
  (fun (z : Y) (t : R) => (nu (A z (c*t)) <= (H*(c*t)^+m)%:E)%E /\
   forall v, 0 < v -> 2*v <= c*t -> ((h*v^+m)%:E <= nu (A z v))%E).
Local Notation ready :=
  (fun (z : Y) (t : R) => 0 < t <= 1 /\ ball z (4*t) `<=` Z).

Hypotheses (hn : 0 <= H) (dp : 0 < delta) (small : 2*H*4^+m*delta < h)
  (cn : 0 <= C) (t4 : 4 <= T) (high : 2*((c/16)^-1+1)*C <= T).
Hypothesis volume : forall z v, ready z v ->
  ((h*v^+m)%:E <= nu (A z v) <= (H*v^+m)%:E)%E.
Hypothesis work : forall z t i,
  (i <= 2*depth N T+4)%N -> bottom/T^+4 <= t -> ready z t ->
  (mass z t <= (D0*t^+m*env i t)%:E)%E ->
  exists v : listQ, local0 v z t /\
    forall y, supp y -> A z (c*t) (p y) -> dist v y <= C0*(a*t).

(** Source for [aer_separation_supply_volume]: blueprint
    eq:ct:majority-matching. Both volume bounds are needed
    only at radii smaller than the working radius. *)
Lemma aer_separation_supply_volume z t :
  ready z t -> size z t.
Proof.
move=> [/andP[tp t1] sub].
have cp : 0 < c by rewrite divr_gt0.
have small0 : c*t <= t by rewrite mulrAC mul1r; lra.
have go v (vp : 0 < v) (vt : v <= t) : ready z v.
  split; first by rewrite vp (le_trans vt t1).
  move=> y hy; exact (sub y (le_trans hy (ler_wpM2l (ler0n R 4) vt))).
split; first exact (andP (@volume z _ (go _ (mulr_gt0 cp tp) small0))).2.
move=> v vp vt.
exact (andP (@volume z v (go v vp (ltac:(by lra))))).1.
Qed.

(** Source for [aer_separation_refine]: blueprint
    eq:ct:node-hypotheses and eq:ct:motion-budget. At
    intermediate radii the same index as on the child
    suffices in the bound for the mass. *)
Theorem aer_separation_refine i x r y s :
  (i < depth N T)%N -> node i x r -> mdist x y <= 2*r ->
  exp (-T) <= s -> 2*s <= r -> bottom/T^+2 <= s -> bottom/T^+4 <= s ->
  (forall z t, s <= t <= r ->
    ball z (4*t) `<=` (ball x (4*r) `&` ball y (8*t)) ->
    (mass z t <= (D0*t^+m*env ((2*i)%N).+2 t)%:E)%E) ->
  node i.+1 y s.
Proof.
move=> idx state near low room floor0 fixed chain.
have [/andP[_ r1] _ sub _ _] := state.
have t1 : 1 <= T by move: t4; lra.
have span : 0 < c <= 1 by rewrite divr_gt0 //= ler_pdivrMr // mul1r ler1n.
have sp := lt_le_trans (real_exponential_positive (@RealExponential.laws R) _) low.
have index : ((2*i).+2 <= 2*depth N T+4)%N.
  by rewrite -add2n -mulnS;
    exact (leq_trans (leq_mul (leqnn 2) idx) (leq_addr _ _)).
apply: (@aer_separation_carried R n m U V p D j q g nu mm
  psi h H delta C b0 T c x y r s Z tau a0 D0 J b u i hn dp small cn
  t1 span high state near low room floor0).
move=> z t st fit.
have bill := chain z t st fit.
have /andP[lo hi] := st.
have good : ready z t.
  split; first by rewrite (lt_le_trans sp lo) (le_trans hi r1).
  by move=> y0 hy; exact (sub _ (fit y0 hy).1).
have [v [cfg _]] := @work z t _ index (le_trans fixed lo) good bill.
by split=> //; [exact (aer_separation_supply_volume good) | exists v].
Qed.

Hypotheses (mt : is_measure tau) (a0n : 0 <= a0) (dn : 0 <= D0)
  (gain : 4* m%:R+1 <= J) (poly : (log T)^+201 <= b)
  (ap : 0 < a) (np : 0 <= N) (cp : 0 <= C0)
  (x2 : 2 <= log T) (nb : 10*(N+1)*log T <= b) (b2 : 2 <= b)
  (cb : C0 <= b) (ct : C <= T^+2).

(** Source for [aer_separation_small_data]: blueprint
    eq:ct:bottom-sup. On the auxiliary balls one uses
    the bound on the mass of the whole node. The extra
    step in the index pays for the smaller radii. *)
Theorem aer_separation_small_data i x r :
  (i <= depth N T)%N -> node i x r -> r <= pow T (10*N)*bottom ->
  (forall z, mdist x z <= r ->
    exists (v : listQ) (e1 f1 : R),
      [ /\ maj (A z (r/64)) v e1 delta, aer_matches v u f1 & e1+f1 <= e0 ]) /\
  (forall y, supp y -> A x (2*r) (p y) -> dist u y <= e0).
Proof.
move=> idx [/andP[rp r1] low sub bill start] thin.
have [floor0 _] := @aer_separation_floor_fixed R T b r t4 low.
have t1 : 1 <= T by move: t4; lra.
have bottom0 := @aer_separation_floor_exp R T b t1 x2 poly.
have quarter : r/16 <= r/4 by lra.
have last := le_trans bottom0 (le_trans floor0 quarter).
have index : ((2*i).+1 <= 2*depth N T+4)%N.
  by rewrite -addn1; apply: leq_add (leq_mul (leqnn 2) idx) _.
apply: (@aer_separation_bottom_lists R n m U V p D j q g nu mm
  psi h H delta C b T a x r N C0 qp u i hn dp small cn t1 high last rp r1
  start _ ap np cp x2 nb b2 idx cb ct thin).
move=> z t /andP[lo hi] inside.
have tp := lt_le_trans (divr_gt0 rp (ltr0n R 4)) lo.
have good : ready z t.
  split; first by rewrite tp (le_trans hi r1).
  by move=> y hy; exact (sub _ (inside _ hy)).
have up := le_trans quarter lo.
have cmp := @aer_separation_fixed_density R m J T D0 (2*i)%N t r
  (D0*r^+m*env (2*i) r) dn t4 gain rp up hi (lexx _).
have control : (mass z t <= (D0*t^+m*env ((2*i)%N).+1 t)%:E)%E.
  have smaller : (mass z t <= mass x r)%E.
    by apply: lee_wpmul2l; [rewrite lee_fin | exact (measure_mono mt inside)].
  by apply: (le_trans (le_trans smaller bill)); rewrite lee_fin.
have [v [cfg cover]] := @work z t _ index (le_trans floor0 up) good control.
have [upper lower] := aer_separation_supply_volume good.
split=> //; exists v; split=> // y hy near.
exact (le_trans (cover y hy near) (ler_wpM2l cp (ler_wpM2l (ltW ap) hi))).
Qed.
End SeparationSupply.
