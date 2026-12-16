(** OpenAI (2026), Proposition 7.4, blueprint ce:weights.
    Transfer of the tilt bound on separated mass to the radial factor. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology realfun normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric MetricSubsetBackground MeasureUP MeasureSupport
  Hom NormDifferentialUP NormClassOneUP NormRegularity RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import RegularityStatement SurfaceRegularity
  NearestTube BaseDistance BundleCut RelativeHeight SingularHeight.
From Federer Require Import RealPower RealPowerNaturalHausdorff RealExponentialUP
  RealExponentialSealed RealExponentialLaws MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP MeasureIntegralUP RadonSupport.
From OpenAI2026aer Require Import ProjectionMass HeightUpper HeightWitness
  RadialWeights TubeRates RadialProjection.
From OpenAI2026aer Require Import TubeTilt TiltBlock.
From mathcomp Require Import ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailedBalls.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation G := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R G (pt @^-1` U)).
Local Notation pos := (fun z : L => pt (set_val z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Variables (S W : set X) (k : R) (s rho : X -> R) (u : X -> E).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => P (pos z)).
Local Notation len := (fun z : L => N (pos z-P (pos z))).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Variable F : E -> Hom E E.
Hypotheses (dp : is_norm_class_one_field N N U P F)
  (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E).
Local Notation t := (fun x : X => s (P x)).
Local Notation z := (fun x : X => N (x-P x)).
Local Notation Y := (U `&` measure_support mu).
Local Notation inside r := (Y `&` [set x | t x < r^+2]).
Local Notation d r := (aer_relative_height Y t z r).
Variable b : X.
Hypotheses (mn : (0 < m <= n)%N) (ub : U b) (sb : measure_support mu b)
  (at_b : t b = 0) (singular : ~ @aer_regular_points R n m U V b).
Local Notation inc := (set_val : L -> G).
Local Notation v := (fun x : X => F x (u (P x))).
Local Notation h := (fun w : L => aer_radial_factor (inc w).2 (v (pos w))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation E0 := (R_n R m).
Local Notation N0 := (inner_norm (@euclidean_inner_productP R m)).
Variable chart : X -> E0.
Local Notation y := (fun x : X => chart (P x)).
Local Notation arg := (fun w : L => t (pos w)).
Local Notation coords := (fun w : L => y (pos w)).
Local Notation disk r := [set w | arg w < r^+2].
Variables (a0 b0 c B : R).
Hypotheses (coordinate : forall x, U x -> t x = (N0 (y x))^+2)
  (ap : 0 < a0) (bp : 0 < b0) (cp : 0 < c) (Bp : 0 < B).
Local Notation separated := (@aer_separated_balls R L V m arg len h a0 b0 c coords).

(** Source for [aer_failed_balls]: blueprint ce:weights,
    between eq:ce:witness and eq:ce:payingweights. The displacement
    and tilt are relative to the centre. The points in a subball
    have mass at least c times the mth power of the witness scale. *)
Definition aer_failed_balls (x : X) (ell g : R) :=
  forall w, N0 (y x-w) <= 4*(a0*ell) -> exists A : set L,
    ((c*ell^+m)%:E <= V A)%E /\
    forall l, A l -> [ /\ N0 (coords l-w) <= a0*ell, b0*g <= len l &
      tilt l <= 1/2 ].

(** Source for [aer_failed_radial]: blueprint ce:weights,
    preceding eq:ce:payingweights. The radial defect is at most
    the tilt, including at the origin by the convention for h. *)
Lemma aer_failed_radial x ell g :
  aer_failed_balls x ell g -> separated (y x) ell g.
Proof.
move=> balls w near; have [A [mass good]] := balls w near.
exists A; split=> // l al.
have [near0 height small] := good l al.
split=> //; first exact (coordinate (set_valP l)).
have low : 1-h l <= tilt l :=
  (aer_base_factor tube dist dp (set_valP l) (inc l).2).1.
by lra.
Qed.

Variables (p : nat) (q : R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation values := (aer_tube_values V s rho u tube F p q).
Local Notation J := ((2+(m+p.-1))%N%:R:R).
Local Notation coef := ((2*B)^+(m+p.-1)/(c*a0^+p.-1*(b0/(2*B))^+2/4)).

(** Source for [aer_tube_height_bounds]: blueprint ce:weights,
    eq:ce:height. At a singular point use the witness of a point
    above half the supremum. Both bounds concern the height integral
    of eq:in:variables on the same tube. *)
Theorem aer_tube_height_bounds (w A H0 E1 R0 M J0 D M0 : R) :
  let r := exp (-w) in
  (2 <= p)%N -> 0 <= D -> values w A H0 E1 R0 M J0 ->
  (V (disk r) <= (M0*r^+m)%:E)%E ->
  (forall x, inside r x -> z x <= D*t x) ->
  (forall x, inside r x -> 0 < z x -> exists ell g : R,
    [ /\ 0 < ell, 4*(a0*ell) <= r/2, z x <= B*g, g <= ell &
      aer_failed_balls x ell g ]) ->
  [ /\ 0 < H0, 0 < d r <= D*r, (forall x, inside r x -> z x <= d r*r),
    H0/r^+2 <= 2 * p%:R*M0*(d r)^+2 &
    real_power (d r) J <= coef*(H0/r^+2) ].
Proof.
move=> r p2 d0 val mass upper fail.
have rp : 0 < r := real_exponential_positive laws _.
have [delta heights [x [ix pos high]]] := aer_singular_supremum tube dist dp
  integral stationary mn ub sb at_b singular rp d0 upper.
have [ell [g [ep small hg ge balls]]] := fail _ ix pos.
have xr : N0 (y x) <= r.
  have hx : s (P x) < r^+2 := ix.2.
  have id : s (P x) = (N0 (y x))^+2 := coordinate ix.1.1.
  rewrite id in hx; apply: ltW.
  rewrite ltNge; apply/negP=> rev.
  by move: hx; rewrite ltNge (lerXn2r 2 (ltW rp) (inner_norm_nonnegative _ _) rev).
have fit : d r*r <= 2*B*g.
  rewrite -mulrA; exact (le_trans (ltW high) (ler_wpM2l (ler0n R 2) hg)).
have t0 l : 0 <= arg l by rewrite /= (coordinate (set_valP l)) sqr_ge0.
have hb l : 0 <= h l <= 1 := aer_radial_factor_bounds _ _.
pose a := exp (m%:R*w).
have a1 : 0 < a := real_exponential_positive laws _.
have norm : a*r^+m = 1.
  have same := aer_exponential_radius_power m rp.
  rewrite /r (real_logarithm_exponential laws) opprK in same.
  by rewrite /a same mulVf ?(gt_eqF (exprn_gt0 m rp)).
have [_ _ _ _ [_ hi _ _]] := val.
have var := integral.1.
have [hp low] := @aer_height_witness R L V var.1 m p a r arg len h rp a1 norm
  t0 hb a0 b0 c (2*B) ap bp cp (mulr_gt0 (ltr0n R 2) Bp) coords
  (y x) (d r) H0 ell g p2 (andP delta).1 hi ep small xr fit ge (aer_failed_radial balls).
split=> //.
apply: (@aer_height_upper R L V var.1 m p a r arg len h rp a1 norm t0 hb
  (d r) M0 H0 p2 (andP delta).1 mass _ hi).
apply: (@measure_almost_everywhere_mono R L V var.1 (measure_support V)
  _ _ (radon_support_complement_null var.1 var.2))=> l sl il.
have hs := @aer_bundle_support R n m U V var l sl.
apply/andP; split; first exact (inner_norm_nonnegative hB _).
exact (heights _ (conj hs il)).
Qed.
End FailedBalls.
