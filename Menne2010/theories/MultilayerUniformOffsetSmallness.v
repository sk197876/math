(** Menne (2010), proof of Lemma 3.11, pp. 384–386. For
    unit outer radius, bounded centres and a fixed comparison
    plane, choose the common variation and tilt threshold by
    contradiction from the normalised sequence limit. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom EuclideanBallVolume MetricClosedBalls CoveringFamilyUP CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardFirstVariationFunctional AllardWeakTopology.
From Menne2010 Require Import MultilayerStatements MultilayerNormalisedOffsetSequence MultilayerOffsetRadii
  ConeLowerBoundLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerUniformOffsetSmallness.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation B x r := (@metric_open_ball R X x r).
Local Notation U F r := (\bigcup_(x in [set` F]) B x r).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Variables (T : projection_grassmann R n k.+1) (Q : nat) (delta s a M L : R).
Local Notation P := (set_val T : Hom E E).
Local Notation cone x z t := (@menne_cone_part R k.+1 l T s x z t).
Local Notation W F f t := (\bigcup_(x in [set` F]) cone x (f x) t).

Record menne_3_11_normalised_data (epsilon : R) (F : {fset X}) (f : X -> X) (V : set GB -> \bar R)
    (d t : R) : Prop := {
  offset_target_bounds : a <= t <= 1;
  offset_radius_sum : d+t = 1;
  offset_centres_nonempty : F != fset0;
  offset_centres_cardinal : (#|`F| <= Q)%N;
  offset_centres_bounded : forall x, x \in F -> mdist (0:X) x <= L /\ mdist (0:X) (f x) <= L;
  offset_centre_slope : forall x y, x \in F -> y \in F -> N (P (y-x)) <= s*N (y-x);
  offset_image_slope : forall x y, x \in F -> y \in F -> N (P (f y-f x)) <= s*N (f y-f x);
  offset_displacements : forall x, x \in F -> N (f x-x) <= d /\ P (f x-x) = f x-x;
  offset_integral_varifold : is_integral_varifold V;
  offset_mass_bound : (V setT <= M%:E)%E;
  offset_ball_lower : forall p, 0 < p <= 1 ->
    (((Q%:R-delta)*omega * p^+k.+1)%:E <= varifold_weight V (U F p))%E;
  offset_variation_bound : (total_first_variation V (U F 1) <= epsilon%:E)%E;
  offset_tilt_bound : forall g : GB -> R, compactly_supported_continuous_functions g -> (forall z, 0 <= g z <= 1) ->
    radon_value V (fun z => g z * mdist T z.2) <= epsilon
}.

Theorem menne_3_11_uniform_normalised_offset :
  0 < delta < 1 -> 0 <= s < 1 -> 0 < a -> 0 <= M -> 0 <= L ->
  exists epsilon : R, 0 < epsilon /\
  forall F f V d t, menne_3_11_normalised_data epsilon F f V d t ->
    (((Q%:R-delta)*omega*t^+k.+1)%:E < varifold_weight V (W F f t))%E.
Proof.
move=> delta_range s_range a0 M0 L0.
apply: contrapT=> failure.
pose e j : R := (j.+1%:R)^-1.
pose data := ({fset X} * (X -> X) * (set GB -> \bar R) * R * R)%type.
have witness j : exists w : data,
    let F := w.1.1.1.1 in let f := w.1.1.1.2 in let V := w.1.1.2 in let d := w.1.2 in let t := w.2 in
    menne_3_11_normalised_data (e j) F f V d t /\
    (varifold_weight V (W F f t) <= ((Q%:R-delta)*omega*t^+k.+1)%:E)%E.
  apply: contrapT=> no_witness; apply: failure.
  exists (e j); split; first by rewrite /e invr_gt0 ltr0n.
  move=> F f V d t valid; rewrite ltNge; apply/negP=> smaller; apply: no_witness.
  exists (F,f,V,d,t); split; first exact: valid.
  exact: smaller.
have [w counter] := choice witness.
pose F j := (w j).1.1.1.1.
pose f j := (w j).1.1.1.2.
pose V j := (w j).1.1.2.
pose d_ j := (w j).1.2.
pose t_ j := (w j).2.
have valid j : menne_3_11_normalised_data (e j) (F j) (f j) (V j) (d_ j) (t_ j) := (counter j).1.
have [psi [d [t [increasing t0 radii d_lim t_lim]]]] := @menne_3_11_offset_radii_subsequence R a d_ t_ a0
  (fun j => offset_target_bounds (valid j)) (fun j => offset_radius_sum (valid j)).
have e_lim : (fun j => (e (psi j) : R^o)) @ \oo --> (0:R^o).
  exact: (cvg_comp psi (fun j => (e j : R^o)) (menne_increasing_cvg increasing) (@cvg_harmonic R)).
have dt1 : d+t <= 1 by rewrite radii.
apply: (@menne_3_11_no_normalised_offset_sequence R k l T Q delta s d t M L
  (fun j => F (psi j)) (fun j => f (psi j)) (fun j => V (psi j)) (fun j => d_ (psi j)) (fun j => t_ (psi j))
  (fun j => e (psi j)) (fun j => e (psi j)) delta_range s_range t0 dt1 M0 L0 d_lim t_lim).
- by move=> j; split; [exact: (offset_centres_nonempty (valid (psi j))) | exact: (offset_centres_cardinal (valid (psi j)))].
- by move=> j; exact: (offset_centres_bounded (valid (psi j))).
- by move=> j; exact: (offset_centre_slope (valid (psi j))).
- by move=> j; exact: (offset_image_slope (valid (psi j))).
- by move=> j; exact: (offset_displacements (valid (psi j))).
- by move=> j; exact: (offset_integral_varifold (valid (psi j))).
- by move=> j; exact: (offset_mass_bound (valid (psi j))).
- move=> p pr; apply: nearW=> j.
  exact: (@offset_ball_lower (e (psi j)) (F (psi j)) (f (psi j)) (V (psi j)) (d_ (psi j)) (t_ (psi j)) (valid (psi j)) p pr).
- by apply: nearW=> j; exact: (counter (psi j)).2.
- by move=> j; exact: (offset_variation_bound (valid (psi j))).
- exact: e_lim.
- exact: e_lim.
- by move=> j; exact: (offset_tilt_bound (valid (psi j))).
Qed.

End MultilayerUniformOffsetSmallness.
