(** Menne (2010), proof of Lemma 3.6, pp. 381–383. Remove the
    varying comparison planes by compactness, then apply the
    stationary contradiction to the selected sequence. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanBallVolume CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardWeakTopology AllardFirstVariationFunctional.
From Menne2010 Require Import ConeLowerBoundLimits MultilayerMovingPlanes MultilayerNormalisedContradiction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerVaryingSequence.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation G := (projection_grassmann R n k.+1).
Local Notation P T := (set_val T : Hom E E).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation U F p := (\bigcup_(x in [set` F]) @metric_open_ball R X x p).

Theorem menne_3_6_no_varying_plane_multilayer_sequence (Q : nat) (delta s L : R)
    (F_ : nat -> {fset X}) (T_ : nat -> G) (V_ : nat -> set GB -> \bar R) (variation_ tilt_ : nat -> R) :
  0 < delta -> 0 <= s < 1 -> 0 <= L -> 0 <= (Q%:R-delta)*omega ->
  (forall j, F_ j != fset0 /\ (#|` F_ j | <= Q)%N /\ [set` F_ j] `<=` metric_closed_ball (0:X) L) ->
  (forall j x y, x \in F_ j -> y \in F_ j -> N (P (T_ j) (y-x)) <= s*N (y-x)) ->
  (forall j, is_integral_varifold (V_ j)) ->
  (forall j, (V_ j setT <= ((Q%:R-delta)*omega)%:E)%E) ->
  (forall p, 0 < p <= 1 -> \forall j \near \oo,
    (((Q%:R-1+delta/2) * omega * p^+k.+1)%:E <= varifold_weight (V_ j) (U (F_ j) p))%E) ->
  (forall j, (total_first_variation (V_ j) (U (F_ j) 1) <= (variation_ j)%:E)%E) ->
  (fun j => (variation_ j : R^o)) @ \oo --> (0:R^o) ->
  (fun j => (tilt_ j : R^o)) @ \oo --> (0:R^o) ->
  (forall j (f : GB -> R), compactly_supported_continuous_functions f -> (forall z, 0 <= f z <= 1) ->
    radon_value (V_ j) (fun z => f z * mdist (T_ j) z.2) <= tilt_ j) -> False.
Proof.
move=> delta0 s_range L0 mass0 centres slope integral mass lower variation var_zero tilt_zero tilt_bound.
have [psi [T [s' [c [inc s'_one slope' c_zero tilt']]]]] :=
  @menne_3_6_fixed_plane_subsequence R k.+1 l F_ T_ V_ tilt_ ((Q%:R-delta)*omega) s
    s_range (fun j => (integral j).1) mass tilt_zero slope tilt_bound.
have tail := menne_increasing_cvg inc.
apply: (@menne_3_6_no_normalised_multilayer_sequence R k l T Q delta s' L
  (fun j => F_ (psi j)) (fun j => V_ (psi j)) (fun j => variation_ (psi j)) delta0 s'_one L0 mass0
  (fun j => centres (psi j)) slope' (fun j => integral (psi j)) (fun j => mass (psi j)) _
  (fun j => variation (psi j)) _ _).
- by move=> p bounds; exact: (@menne_increasing_cvg psi inc _ (lower p bounds)).
- exact: (cvg_comp psi (fun j => (variation_ j : R^o)) tail var_zero).
- by exists c.
Qed.

End MultilayerVaryingSequence.
