(** Federer (1969), 4.3.17(1), p. 457. For a proper class-one
    bi-Lipschitz chart, the actual current rescaling converges
    locally flat to the image under the actual differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import
  Hom GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormRegularity InnerNorm
  HilbertFormCompactness LipschitzUP LipschitzBasic NormMetricScaleContinuity
  AffineMaps EuclideanAffineSmooth
  CurrentSpaces CurrentProperSupport CurrentLipschitzPushforwardSealed
  CurrentLipschitzPushforwardBasic CurrentLipschitzPushforwardSmooth
  CurrentPushforwardMapAgreement EuclideanFundamentalCurrent
  CurrentDilation FlatCurrentsUP
  CurrentTangentLocalFlat CurrentTangentRescaling CurrentTangentRescalingMap
  CurrentTangentAffineModel CurrentTangentChartScaling
  CurrentTangentChartFlatLimit CurrentTangentCoerciveProper
  CurrentTangentChartConjugacy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentChartActualLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables j n : nat.
Local Notation m := j.+1.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i :=
  (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hNX i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) m).
Local Notation Im i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation Local i j :=
  (@is_locally_metric_lipschitz R (XT i) (XT j) (Full i)).
Local Notation Flat i := (@is_locally_flat_current R h2 i m (Full i) (hFull i)).
Local Notation Proper i j T f :=
  (@is_current_proper_on_support R h2 i j m (Full i) (hFull i)
    (Full j) T f (Im i)).
Local Notation Push i j f hf T hT hp :=
  (@CurrentLipschitzPushforward.value R h2 i j m (Full i) (Full j)
    (hFull i) (hFull j) f (Im i) hf T hT hp).
Local Notation E := (@euclidean_fundamental_current R h2 m).
Variables (f : X m -> X n) (b : X m) (D : Hom (X m) (X n)).
Variables (a c : R).
Hypotheses (ha : 0 < a) (hc : 0 < c).
Hypothesis hFClass : norm_class (hNX m) (hNX n) (Full m) f 1%N.
Hypothesis hD : has_norm_differential (NX m) (NX n) (Full m) f b D.
Hypothesis hFC : forall x y,
  a * NX m (x - y) <= NX n (f x - f y) <= c * NX m (x - y).
Hypothesis hDL : forall x, a * NX m x <= NX n (D x).
Hypothesis hf : Local m n f.
Hypothesis hP : forall T, Proper m n T f.
Arguments hP : clear implicits.
Variable k : Hom (X n) (X m).
Hypothesis hK : cancel D k.
Hypothesis hE : Flat m E.
Local Notation T := (Push m n f hf E hE (hP E)).
Local Notation F r := (@current_tangent_chart_rescale R m n f b r).
Local Notation d r := (fun x : X m => r *: (x - b)).
Local Notation P := (@current_tangent_affine_model R h2 n m D k hK 0).

(** Source for [chart_lipschitz_or_continuous]:
    The rescaled class-one chart of 4.3.16, p. 457, is continuous by its
    Lipschitz bound. *)
Local Lemma chart_lipschitz_or_continuous (g : X m -> X n) d0 :
  0 <= d0 -> (forall x y, NX n (g x - g y) <= d0 * NX m (x - y)) ->
  Local m n g /\ continuous (g : XT m -> XT n).
Proof.
move=> hd hG.
have h : @is_metric_lipschitz_bound R (XT m) (XT n) (Full m) g d0.
  split; first exact hd.
  by move=> x y _ _; rewrite !real_norm_metric_distanceE; exact: hG.
split; first exact: metric_lipschitz_is_local (metric_lipschitz_of_bound h).
apply: (@metric_fixed_lipschitz_continuous R (XT m) (XT n) g d0 hd).
by move=> x y; rewrite !real_norm_metric_distanceE; exact: hG.
Qed.

(** Source for [chart_bound]:
    The whole chart carries the common upper Lipschitz bound in 4.3.16, p.
    457. *)
Local Lemma chart_bound r (hr : 0 < r) x y :
  a * NX m (x-y) <= NX n (F r x - F r y) <= c * NX m (x-y).
Proof. exact: (@current_tangent_chart_rescale_bounds R m n f b a c r hr hFC x
  y). Qed.

(** Source for [chart_low]:
    The whole chart carries the lower distance bound in 4.3.16, p. 457. *)
Local Lemma chart_low r (hr : 0 < r) x : a * NX m x <= NX n (F r x).
Proof.
have h := (andP (chart_bound hr x 0)).1.
by rewrite subr0 /current_tangent_chart_rescale scaler0 addr0 subrr scaler0
  subr0 in h.
Qed.

(** Source for [chart_proper]:
    The inverse image bound in 4.3.16, p. 457, establishes properness on the
    actual source support. *)
Local Lemma chart_proper r (hr : 0 < r) (S : C m) : Proper m n S (F r).
Proof.
have hUpper x y := (andP (chart_bound hr x y)).2.
have [_ hC] := chart_lipschitz_or_continuous (ltW hc) hUpper.
exact: (@current_tangent_coercive_proper R h2 m n m (F r) a hC ha
  (@chart_low r hr) S).
Qed.

(** Source for [current_tangent_actual_chart_limit]:
    The actual derivative current model is the ordinary local flat limit of
    the original chart image, as on pp. 456–457. *)
Theorem current_tangent_actual_chart_limit :
  @is_current_local_flat_limit_at_infinity R h2 n m
    (fun r hr => @current_tangent_rescale R h2 n m (f b) r hr T) P.
Proof.
have hPD S := @current_tangent_affine_model_proper R h2 n m D k hK S 0.
have hPS S : Proper m n S D.
  have he : (fun x : X m => 0 + D x) = D by apply: funext=> x; rewrite add0r.
  by move: (hPD S); rewrite he.
have hL := @current_tangent_chart_flat_limit R h2 j n f b D a c ha hc
  hFClass hD hFC hDL chart_proper hPS hE.
have hTF := (@CurrentLipschitzPushforward.laws R h2 m n m
  (Full m) (Full n) (hFull m) (hFull n) f (Im m) hf E hE (hP E)).1.
move=> W hW hC eps he.
have [L [hPos hN]] := hL W hW hC eps he.
exists L; split=> // r hr hLr.
have hUpper x y := (andP (chart_bound hr x y)).2.
have [hFl _] := chart_lipschitz_or_continuous (ltW hc) hUpper.
have hDh := @current_tangent_rescale_map_local R m b r hr.
have hComposite x y : NX n (F r (d r x) - F r (d r y)) <=
    (r*c)*NX m (x-y).
  have hh := hUpper (d r x) (d r y).
  have eXY : (x-b)-(y-b) = x-y by rewrite opprB addrA subrK.
  have eD : d r x - d r y = r *: (x-y) by rewrite -scalerBr eXY.
  by move: hh; rewrite eD inner_normZ
    (ger0_norm (ltW hr)) mulrCA mulrA.
have [hFComp hCC] := chart_lipschitz_or_continuous
  (mulr_ge0 (ltW hr) (ltW hc)) hComposite.
have hLow x : (r*a)*NX m (x-b) <= NX n (F r (d r x)).
  have := chart_low hr (d r x).
  by rewrite inner_normZ (ger0_norm (ltW hr))
    mulrCA mulrA.
have hComp := @current_tangent_centred_coercive_proper R h2 m n m
  (fun x => F r (d r x)) b (r*a) hCC (mulr_gt0 hr ha) hLow E.
have hScale := @current_tangent_chart_rescale_image R h2 m n f b r hr
  hDh hFl hf hE (chart_proper hr) (hP E) hTF hFComp hComp.
have hNear := hN r hr hLr.
have eF (hFl' : Local m n (F r)) (hp : Proper m n E (F r)) :
    Push m n (F r) hFl' E hE hp =
    Push m n (F r) hFl E hE (@chart_proper r hr E).
  exact: current_lipschitz_pushforward_data_independent.
have eP (hDL' : Local m n D) : Push m n D hDL' E hE (hPS E) = P.
  have hDS := @euclidean_affine_map_smooth R m n (Full m) (hFull m) D
    (linear_affine_map (hom_as_linear D)).
  rewrite (@current_lipschitz_pushforward_smooth R h2 m n m
    (Full m) (Full n) (hFull m) (hFull n) D (Im m) hDL' hDS E hE (hPS E)).
  apply: (@current_pushforward_map_agreement R h2 m n m (Full m) (Full n)
    (hFull m) (hFull n) D (fun x => 0 + D x) (Im m) (Im m) hDS
    (@current_tangent_affine_model_smooth R n m D 0) E (hPS E)
    (@current_tangent_affine_model_proper R h2 n m D k hK E 0)).
  by move=> x _; rewrite add0r.
rewrite eF eP in hNear.
by rewrite hScale.
Qed.
End CurrentTangentChartActualLimit.
