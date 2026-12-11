(** Federer (1969), 5.2.6, pp. 540–541. One compact
    cutoff suffices for all sufficiently small
    regularization radii on each fixed inner ball. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanNormClosedBalls InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormRegularity NormOpenDomainLaws EuclideanLebesgueDimensions
  CoveringFamilyUP MetricClosedBalls SymmetricForms Distributions CurrentMapDifferential
  MeasureIntegralUP SummableRealFunctionUP PartialFunctionBasic EllipticL2 ConstantEllipticHarmonic
  EllipticDistributionSystem EllipticInwardBalls EllipticDistributionCutoff
  EllipticRegularizedSystem EllipticRegularizedScalarWords EllipticGlobalSmoothing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EllipticLocalSmoothingBalls.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation e := (@coordinate_basis R m).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation DD W hW := (@distribution_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation dv W hW := (@distribution_value R X R^o NX NS GX GS W hW).
Variable b : T.
Variables r rho : R.
Local Notation U := (metric_open_ball b rho).
Local Notation V := (metric_open_ball b r).
Local Notation hU := (@elliptic_euclidean_ball_interior R m b rho).
Local Notation hV := (@elliptic_euclidean_ball_interior R m b r).
Local Notation D := (@current_map_differential R m k V).
Local Notation K := (@metric_closed_ball R XT b ((r+rho)/2)).
Variables (A : S_m H R^o 2) (Ds : 'I_k -> DD U hU) (M : R).

(** Source for [elliptic_regularized_families_on_inner_ball]:
    the fixed-ball formulation of the regularization
    in Federer 5.2.6, pp. 540–541. The chosen radii tend
    to zero, and every compact support inside V lies
    in the region where the extension agrees with Ds. *)
Theorem elliptic_regularized_families_on_inner_ball :
  0 < r -> r < rho ->
  @is_elliptic_distributional_equation R m k U hU A Ds ->
  @has_elliptic_distributional_gradient_bound R m k U hU Ds M ->
  exists (Ts : 'I_k -> DD setT hFull) (eps : nat -> R) (f : nat -> seq 'I_m -> X -> Y),
    (forall n, 0 < eps n) /\
    (forall d, 0 < d -> exists n, forall i, (n <= i)%N -> eps i < d) /\
    (forall j (q : DT setT hFull) (p : DT U hU),
      (forall x, ~ K x -> tv setT hFull q x=0) ->
      (forall x, U x -> tv U hU p x=tv setT hFull q x) ->
      dv setT hFull (Ts j) q=dv U hU (Ds j) p) /\
    (forall n s, norm_class_all_orders GX GY V (f n s)) /\
    (forall n s x, V x -> forall i, D (f n s) x (e i)=f n (i::s) x) /\
    (forall n, is_constant_elliptic_harmonic V A (f n [::])) /\
    (forall n s, 0<s -> s<r ->
      (elliptic_ball_l2_norm b s (partial_function_total
        (fun x : T => (D (f n [::]) x : inner_metric_space hH))) <= M%:E)%E) /\
    forall n s j (p : DT setT hFull),
      is_measure_integral mu (real_total_integrand (fun x => f n s x j*tv setT hFull p x))
        (dv setT hFull (@elliptic_distribution_word R m (Ts j) s)
          (@elliptic_scalar_test_smoothing R m (eps n) p))%:E.
Proof.
move=> hr hrR hEq hNorm.
pose rK := (r+rho)/2.
pose gap := rK-r.
have hrK : rK < rho by rewrite /rK; lra.
have hGap : 0 < gap by rewrite /gap /rK; lra.
have hK := @euclidean_norm_closed_ball_compact R m b rK.
have hSame (x y : X) : mdist (x:XT) (y:XT) = mdist (x:T) (y:T) by [].
have hKU : K `<=` U.
  move=> x hx.
  change (is_true (mdist (b:XT) (x:XT)<=rK)) in hx.
  rewrite hSame in hx.
  exact: le_lt_trans hx hrK.
have hA (j : 'I_k) := @elliptic_distribution_cutoff_extension R m U hU (Ds j) K hK hKU.
have [Ts hTs] := choice hA.
have [eps [he [hAnt hEps]]] := @elliptic_positive_radii_decrease R gap hGap.
have hTube n x y (hy : V y) (hxy : NX (x-y)<=eps n) : K x.
  change (is_true (mdist (b:XT) (x:XT)<=rK)).
  rewrite hSame.
  apply: le_trans (metric_triangle b (y:T) (x:T)) _.
  have h := le_trans hxy (andP (he n)).2.
  have hYX : mdist (y:T) (x:T)<=gap.
    by rewrite metric_sym inner_metric_distanceE.
  have hh := ltr_leD hy hYX.
  have hR : r+gap=rK by rewrite /gap addrC subrK.
  by move: (ltW hh); rewrite hR.
have hPick n := @elliptic_regularized_system_exists R m k U b r hU hV
  K hK hKU A Ds Ts (eps n) M (andP (he n)).1 (hTube n) hEq hNorm hTs.
have [f hf] := choice hPick.
exists Ts,eps,f; split; first by move=> n; exact: (andP (he n)).1.
split=> //; split=> //.
split; first exact: (fun n => (hf n).1).
split; first exact: (fun n => (hf n).2.1).
split; first exact: (fun n => (hf n).2.2.1).
split; first exact: (fun n => (hf n).2.2.2.1).
exact: (fun n => (hf n).2.2.2.2).
Qed.
End EllipticLocalSmoothingBalls.
