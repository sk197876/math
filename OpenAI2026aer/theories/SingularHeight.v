(** OpenAI (2026), Proposition 7.4 and Corollary 7.5.
    The alternative at a singular support point. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology realfun normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric MetricSubsetBackground MeasureUP MeasureSupport
  Hom NormDifferentialUP NormClassOneUP NormRegularity RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import RegularityStatement SurfaceRegularity
  NearestTube BaseDistance BundleCut RelativeHeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SingularHeight.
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

(** Source for [aer_singular_displacement]: blueprint ce:weights,
    following eq:ce:payingheight, and ce:constancy. If the support
    has zero displacement on a base ball then the given point is
    regular. *)
Theorem aer_singular_displacement (r : R) :
  0 < r -> exists x, inside r x /\ 0 < z x.
Proof.
move=> rp; apply: contrapT=> flat; apply: singular.
pose O := U `&` [set x | t x < r^+2].
have oo : open O.
  have [_ [Dt [st _]]] := aer_base_radius tube dist dp.
  move=> x [ux tx]; apply: filterI (open_nbhs_nbhs (conj (aer_tube_open tube) ux)) _.
  have ct := @aer_scalar_continuous_at R n U t x (norm_class_one_zero st) ux.
  exact (ct _ (open_nbhs_nbhs (conj (@open_lt R (r^+2)) tx))).
have ob : O b by split=> //; change (s (P b) < r^+2); rewrite at_b exprn_gt0.
have sub : O `&` measure_support mu `<=` S.
  move=> x [[ux tx] sx].
  have eqn : x = P x.
    apply/eqP; apply: contrapT=> bad; apply: flat; exists x; split.
    - by split=> //; split.
    by rewrite inner_norm_gt0 subr_eq0; apply/negP.
  by rewrite eqn; exact (aer_tube_range tube ux).
exact (@aer_corollary_7_5 R n m mn U V S O b (aer_tube_open tube) integral
  stationary (aer_tube_manifold tube) oo (@subIsetl _ _ _) sub ob sb).
Qed.

(** Source for [aer_singular_supremum]: blueprint ce:weights,
    eq:ce:height. Positive displacement supplies a witness above
    half the supremum at every small radius. *)
Theorem aer_singular_supremum (r D : R) :
  0 < r -> 0 <= D -> (forall x, inside r x -> z x <= D*t x) ->
  [ /\ 0 < d r <= D*r, (forall x, inside r x -> z x <= d r*r) &
    exists x, [ /\ inside r x, 0 < z x & d r*r < 2*z x ] ].
Proof.
move=> rp dp0 upper.
exact (aer_relative_height_bounds rp dp0 (aer_singular_displacement rp) upper).
Qed.

End SingularHeight.
