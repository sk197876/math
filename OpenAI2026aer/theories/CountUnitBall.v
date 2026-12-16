(** OpenAI (2026), Lemma 2.5. The scalar estimate on
    concentric balls of radii one, two and four. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormRegularity HilbertFormCompactness
  FiniteNormEquivalence EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureBasic MeasureIntegralUP MeasureAlmostUP SummableRealFunctionUP
  CompactSupportFunctionUP RadonMeasureUP RadonCompactScalarIntegral.
From CalderonZygmund1952 Require Import CompactPartial.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialDensity
  PotentialGradient PotentialWeakSum CountMeasure CountAction CountPotential
  CountBall CountIdentification CountThreshold CountUniform
  TotalVariation VariationOpen MassVariation CountVariation CountConclusion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountUnitBall.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation V := (R_n R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation int f b := (is_measure_integral vol (real_total_integrand f) b%:E).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).

Local Notation valL := (@aer_integral_value R m vol).
Local Notation signed := (aer_signed_measure R m).
Local Notation sm f := (summable_real_functions vol f).
Local Notation U b := [set x : X | N x < b].
Local Notation W := (omega * (2:R)^+m).

(** Source for [aer_scalar_unit]: blueprint lt:scalar.
    A bounds the reference density and w0 bounds the reference
    volume from below. G and J multiply the energy in the
    gradient equation and the area comparison, respectively.
    The second threshold is available for any prescribed bounds
    on a normalised test and its area error. *)
Theorem aer_scalar_unit (A G J w0 d : R) :
  (0 < m)%N -> 0 <= A -> 0 <= G -> 0 < w0 -> 0 < d -> d < 1/2 ->
  exists B t : R, [ /\ 0 <= B, 0 < t,
    (forall H L : R, exists u : R, 0 < u /\ u <= t /\
      forall eps, 0 <= eps -> eps <= u -> L*eps + B*eps*H <= 1/4) &
    forall (f : V -> R) (sf : sm f) (fn : forall x, 0 <= f x)
      (nu mu : set X -> \bar R) (mn : is_measure nu) (rn : is_radon_measure nu)
      (mm : is_measure mu) (rm : is_radon_measure mu) (a : V -> R)
      (F : 'I_m -> 'I_m -> signed) (g : 'I_m -> signed) (eps w : R),
      0 <= eps -> eps <= t -> mu (U 2) = w%:E -> w0 <= w ->
      measure_almost_everywhere vol [set x | U 2 x -> exists j : nat, f x = j%:R] ->
      (forall x, U 1 x -> `|a x| <= A) ->
      (forall (Z : set X) (p : R), Z `<=` U 2 ->
        (vol Z <= p%:E)%E -> (mu Z <= (A * p)%:E)%E) ->
      aer_count_comparison f mn rn mm rm a (J*eps) ->
      aer_gradient_equation (aer_count_action sf fn) F g ->
      aer_gradient_cost F g <= G*eps ->
      exists q : nat, aer_scalar_conclusion f mn rn mm rm d w A (B*eps) (J*eps) q ].
Proof.
move=> mp an gn w0p dp dh.
have [B [bn estimate]] := aer_count_uniform mp gn.
have wp : 0 < W := mulr_gt0 (euclidean_unit_ball_volumeE R m).2
  (exprn_gt0 m (ltr0n R 2)).
have [t [tp small]] := aer_count_volume_threshold A B wp w0p dp.
exists B,t; split=> //.
- move=> H L; exact (aer_count_test_threshold B L H tp).
move=> f sf fn nu mu mn rn mm rm a F g eps w en et volume le ints ab wb area eq cost.
have [smallb rel] := small eps w en et le.
have [c [weak tests]] := estimate f sf fn F g eps eq cost.
exact (aer_count_conclusion sf fn mp ints volume (lt_le_trans w0p le) dh an ab wb area
  (mulr_ge0 bn en) smallb rel weak tests).
Qed.

(** Source for [aer_selected_mass_bound]: blueprint eq:lt:scalar-mass.
    A bound for the prescribed multiplicity suffices to make
    the constant independent of the selected integer. *)
Theorem aer_selected_mass_bound (f : V -> R) (nu mu : set X -> \bar R)
    (mn : is_measure nu) (rn : is_radon_measure nu)
    (mm : is_measure mu) (rm : is_radon_measure mu)
    (d w A B J eps : R) (q Q : nat) (rho : set X -> \bar R) :
  0 <= A -> 0 <= B -> 0 <= eps -> (q <= Q)%N ->
  aer_scalar_conclusion f mn rn mm rm d w A (B*eps) (J*eps) q ->
  aer_total_variation (aer_mass_action mn rn mm rm q%:R) rho ->
  (rho (U (1:R)%R) + mu (U (1:R)%R `&` [set x | f x <> q%:R]) <=
    ((J + A * ((8+4*Q%:R)*B))*eps)%:E)%E.
Proof.
move=> an bn en qQ sel tv; apply: (le_trans (aer_selected_mass sel tv)).
rewrite lee_fin (mulrDl J) -!mulrA lerD2l.
apply: (ler_wpM2l an); apply: (ler_wpM2r (mulr_ge0 bn en)).
by rewrite lerD2l ler_pM2l ?ltr0n // ler_nat.
Qed.
End CountUnitBall.
