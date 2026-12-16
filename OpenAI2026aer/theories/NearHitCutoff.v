(** OpenAI (2026), Proposition 4.3. Cost of passing to the
    local Euclidean tests on a compact set of representatives. *)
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
  ContactHeatKernel ContactScalar ContactRoom.
From OpenAI2026aer Require Import ContactAction LocalisationWeight LocalisationCost
  NearHitImages NearHitKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section NearHitCutoff.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation G s := (@aer_gaussian R V 0 s n).
Local Notation d u := (mdist (0 : X) u).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (@real_power R (2*pi) (-(n%:R/2))).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation lattice := {ffun 'I_n -> int}.
Local Notation ball := (@metric_closed_ball R V).
Local Notation K := (@aer_contact_gaussian R n).
Local Notation cube := (@aer_contact_cube R n).

Local Notation Gx x s := (@aer_gaussian R V x s n).
Local Notation U := (@aer_contact_gaussian R n 1).
Variables C D k : R.

(** Source for [aer_near_hit_cutoff]: blueprint ct:separated,
    before eq:ct:nearhit-bank. The exponent in the growth
    bound for the mass is the same as in Lemma 4.2. The
    estimate applies to a positive or signed functional. *)
Theorem aer_near_hit_cutoff :
  0 <= C -> 0 < k ->
  exists c : R, 0 < c /\
  forall l r s T e d a : R, 0 < r -> k*r <= l -> 1 <= T -> 0 < e -> e <= 1 ->
    0 < s -> s <= c * e^+2 * r / T^+2 ->
    0 < d -> a <= d*r^+n * E (D*T) ->
  forall (x : X) (Y : metricType R) (j : Y -> X) (w : Y -> line)
    (A : (Y -> R) -> R),
    @aer_contact_room R n l x r -> continuous j -> (forall y, cube l (j y)) ->
    continuous w -> (forall y, 0 <= w y <= 1) ->
    (forall y, mdist x (j y) < r -> w y = 1) ->
    @aer_contact_action R Y setT A (C*a) ->
    `|A (fun y => K l (x-j y,s)) - A (fun y => w y * Gx x s (j y))| <= e/4*d.
Proof.
move=> cn kp.
have [M [mp bound]] := @aer_localisation_period_bound R n
  (fun x => U (x,1)) (@aer_contact_gaussian_continuous R n 1 1 ltr01 ltr01)
  (@aer_contact_gaussian_periodic R n 1 1 ltr01 ltr01).
have [c [cp cost]] := @aer_localisation_cost R n C M 1 D k cn mp ltr01 kp.
exists c; split=> // l r s T e d a rp kl t1 ep e1 sp small dp mass
   x Y j w A room cj inside cw wr full act.
have [_ ls pay] := cost r l s T e d a rp kl t1 ep e1 sp small dp mass.
rewrite mul1r in pay.
have lp := lt_le_trans (mulr_gt0 kp rp) kl.
pose h := (s^+n)^-1*E (-((e*(r/s))^+2/4)).
have hp : 0 <= h.
  apply: mulr_ge0; last exact (ltW (real_exponential_positive laws _)).
  by rewrite invr_ge0 exprn_ge0 ?ltW.
have ck : continuous (fun y => K l (x-j y,s)).
  move=> y; exact (@continuous_comp Y X line (fun z => x-j z) (fun u => K l (u,s)) y
    (@continuousB R X Y (fun _ => x) j y (@cst_continuous Y X x y) (@cj y))
    (@aer_contact_gaussian_continuous R n l s lp sp _)).
have [cg _ _] := @aer_near_hit_kernel_continuous R n V x Y j (fun _ => s)
  cj (@cst_continuous Y line s) (fun _ => sp).
have cf : continuous (fun y => (w y*Gx x s (j y) : line)).
  move=> y; exact (@continuousM R Y w _ y (cw y) (cg y)).
have eqn : C*a*(h*M) = C*h*M*a by ring.
rewrite -eqn in pay.
apply: (le_trans _ pay).
apply: (@aer_contact_action_diff_bound R Y setT _ _ act _ _ _
  ck cf (mulr_ge0 hp (ltW mp)))=> y _.
have er := ler_wpM2r (ltW rp) e1; rewrite mul1r in er.
have fit : @aer_contact_room R n l x (e*r).
  by move=> u hu; exact (room u (le_trans hu er)).
have /andP[lo hi] := @aer_near_hit_images R n l s (e*r) x (j y) (w y)
  sp ls (ltW (mulr_gt0 ep rp)) fit (inside y) (wr y)
  (fun le => full y (lt_le_trans le er)).
rewrite (ger0_norm lo); apply: (le_trans hi).
rewrite -[e*r/s]mulrA.
exact (ler_wpM2l hp (bound _)).
Qed.
End NearHitCutoff.
