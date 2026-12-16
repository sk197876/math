(** OpenAI (2026), Proposition 7.3. The defect measure in the original coordinates *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom Bilinear
  InnerNorm InnerMetric MetricClosedBalls MetricSubsetBackground MetricDensities
  EuclideanBallVolume MeasureSupport MeasureAlmostUP MeasureAlmostBasic
  MeasureApproximateTangentUP PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalIntegralDensity AllardLocalFirstVariation AllardCompactnessStatement AllardRectifiableVarifolds.
From Menne2010 Require Import ApproximationStatement.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From OpenAI2026aer Require Import TypicalPoints InitialCylinder LocalMassControl.

From Menne2012 Require Import ProjectionPairGeometry.
From OpenAI2026aer Require Import TypicalCylinder InitialInfluence InwardFailedEntries.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedInitial.
Variables (R : realType) (k l : nat).
Local Notation n := (k + l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation G := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation B d := (@metric_closed_ball R (X d)).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variable U : set (X n).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation typical := (@aer_typical_point R n k U V).
Local Notation cylinder := (@aer_cylinder R k l).
Local Notation defect := (@aer_projected_defect R k l U V).
Hypotheses (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E).

(** Source for [aer_glued_initial_data]: blueprint ce:new-typical,
    eq:ce:typical. Keep the density at the centre when choosing
    the orthogonal splitting. *)
Lemma aer_glued_initial_data a :
  typical a -> U a /\ exists Q T p q, @aer_density_stratum R n k U V Q a /\
    partial_function_graph (@approximate_tangent_plane R n k mu) a T /\
    mk2_8_2_projections T p q /\ @aer_initial_chart R k l U V a Q T p q.
Proof.
move=> [ua [Q [T [qp [density [tan [weak [_ err]]]]]]]].
have [p [q frame]] := @mk2_adapted_projection_pair_exists R k l T.
have split0 := mk2_8_2_projections_menne frame.
split=> //; exists Q, T, p, q; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //.
move=> eps ep.
have [b [bp good]] := @aer_initial_defect R k l U V a p q T split0
  ou integral stationary ua tan Q err eps ep.
have [u [up [_ cone]]] := @aer_support_cone R k l U V a p q T split0
  ou integral stationary ua tan eps ep.
have [v [vp vol]] := aer_uniform_ball_mass ou integral stationary ua density.
exists (Num.min b (Num.min (u/2) v)); split; first by rewrite !lt_min bp vp divr_gt0.
move=> r; rewrite !le_min=> /andP[rp /andP[rb /andP[ru rv]]].
have [sub [thin [small limit]]] := good _ (introT andP (conj rp rb)).
have [_ mass] := vol _ (introT andP (conj rp rv)).
split=> //; split; last by split=> //; split.
move=> x sx cx; split; first exact (thin _ sx cx).
apply: (cone x sx _).2.
rewrite /metric_closed_ball /mkset metric_sym inner_metric_distanceE.
have near := @aer_horizontal_distance R k l a p q T split0 x.
apply: le_trans (le_trans near (lerD cx.1 cx.2)) _.
by move: ru; rewrite ler_pdivlMr // mulr_natr mulr2n.
Qed.

Variables (a : X n) (Q : nat) (T : G) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation base := (fun x : X n => (p (x-a) : X k)).
Local Notation region r := (cylinder a p q r).
Local Notation bad r := (region r `\` @aer_density_stratum R n k U V Q).
Local Notation initial := (@aer_initial_chart R k l U V a Q T p q).
Local Notation pairs r := (@aer_inward_failed_pairs R n k U V T base (bad r)).

(** Source for [aer_glued_base]: blueprint ce:new-typical,
    the orthogonal projection onto the tangent plane. *)
Lemma aer_glued_base :
  initial -> forall x y, N k (base x-base y) = N n (set_val T (x-y)) /\
    N k (base x-base y) <= N n (x-y).
Proof.
move=> [_ [split0 _]] x y.
rewrite -(linB (hom_linear p)) opprB addrA subrK.
have [left _ _] := menne_projection_norms split0 (x-y).
split; first exact (esym left).
exact (menne_projection_contract split0 _).1.
Qed.

(** Source for [aer_glued_cylinder]: blueprint ce:new-typical,
    eq:ce:cone, eq:ce:defectmeasure and eq:ce:initialdefect.
    All bounds refer to the unscaled cylinder. *)
Definition aer_glued_cylinder (eps r : R) :=
  [ /\ region r `<=` U,
    (forall x, measure_support mu x -> region r x ->
      N l (q (x-a)) <= r/2 /\ N l (q (x-a)) <= eps*N k (base x)),
    (forall x s, B n a r x -> 0 < s <= r ->
      (mu (B n x s) <= ((Q%:R+1)*omega*2^+k*s^+k)%:E)%E) &
    forall s, 0 < s <= r -> (defect a p q Q r (B k 0%R s) <= (eps*s^+k)%:E)%E ].

(** Source for [aer_glued_small_scale]: blueprint ce:new-typical
    and ce:center, eq:ce:charge to eq:ce:influence. Choose the
    tolerance after fixing the charge per failed ball. The
    projection of the restriction to the multiplicity defect
    then controls every family of failed pairs at this scale. *)
Theorem aer_glued_small_scale (eps K c : R) :
  initial -> 0 < eps -> 1 < K -> 0 < c ->
  exists d, 0 < d /\ forall r, 0 < r <= d ->
    [ /\ aer_glued_cylinder eps r,
      (forall x, U x -> measure_support mu x -> bad r x -> N n (x-a) <= 2*N k (base x)) &
      forall j a0 b0 M (F : set (X k * R)), 0 < M -> 0 < a0 <= 1 ->
        (forall y ell, F (y,ell) -> N k y+ell <= r) ->
        pairs r j a0 b0 c M F -> aer_failure_limits F K ].
Proof.
move=> init ep k1 cp.
have high : 0 < Num.min eps 1 by rewrite lt_min ep ltr01.
have [eta [d [/andP[e0 e1] _ dp good]]] :=
  @aer_initial_influence R k l U V integral.1 a p q Q T K c (Num.min eps 1)
    init k1 cp high.
move: e1; rewrite le_min=> /andP[small cap].
exists d; split=> // r rr.
have [sub cone mass defect0 limits] := good r rr.
split.
- split=> //.
  + move=> x sx cx; have [bound est] := cone x sx cx; split=> //.
    exact (le_trans est (ler_wpM2r (inner_norm_nonnegative (IP k) _) small)).
  + move=> s sr; apply: le_trans (defect0 s sr) _.
    by rewrite lee_fin; apply: ler_wpM2r small; rewrite exprn_ge0 ?ltW //; exact (andP sr).1.
- move=> x _ sx [cx _].
  have bound := @aer_horizontal_distance R k l a p q T init.2.1 x.
  have le := le_trans (cone x sx cx).2
    (ler_piMl (inner_norm_nonnegative (IP k) _) cap).
  by rewrite mulr_natl mulr2n; exact (le_trans bound (lerD (lexx _) le)).
move=> j a0 b0 M F mp low contained fail.
apply: limits.
exact (@aer_inward_failure_charge R n k U V T base (bad r) j a0 b0 c M
  ou integral stationary (fun x y => (aer_glued_base init x y).2)
  mp low F r contained fail).
Qed.
End GluedInitial.
