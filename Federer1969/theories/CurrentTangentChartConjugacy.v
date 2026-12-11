(** Federer (1969), 4.3.16, pp. 456–457. The rescaled image
    current is exactly the image of the fundamental current
    under the rescaled chart, by invariance of the source. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity
  InnerNorm HilbertFormCompactness LipschitzUP CurrentSpaces
  CurrentProperSupport CurrentLipschitzPushforwardSealed
  CurrentLipschitzPushforwardBasic CurrentLipschitzPushforwardSmooth
  FlatCurrentsUP EuclideanFundamentalCurrent CurrentDilation
  CurrentTangentRescaling CurrentTangentRescalingMap
  CurrentTangentFundamentalDilation CurrentTangentFundamentalTranslation
  CurrentTangentChartScaling
  CurrentTangentLipschitzComposition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentChartConjugacy.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables m n : nat.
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
Variables (f : X m -> X n) (b : X m) (r : R).
Hypothesis hr : 0 < r.
Local Notation s := (fun x : X n => r *: (x - f b)).
Local Notation d := (fun x : X m => r *: (x - b)).
Local Notation F := (@current_tangent_chart_rescale R m n f b r).
Local Notation hDS := (@current_tangent_rescale_map_smooth R m b r).
Local Notation hSP S :=
  (@current_tangent_rescale_map_proper R n (f b) r hr h2 m S).
Local Notation hSS := (@current_tangent_rescale_map_smooth R n (f b) r).
Local Notation hSL := (@current_tangent_rescale_map_local R n (f b) r hr).
Hypothesis hD : Local m m d.
Hypothesis hF : Local m n F.
Hypothesis hLocal : Local m n f.
Hypothesis hE : Flat m E.
Hypotheses (hPF : forall T, Proper m n T F) (hp : Proper m n E f).
Arguments hPF : clear implicits.
Hypothesis hS : Flat n (Push m n f hLocal E hE hp).
Hypothesis hComp : Local m n (fun x => F (d x)).
Hypothesis hProperComp : Proper m n E (fun x => F (d x)).

(** Source for [current_tangent_chart_rescale_image]:
    The two maps in the equality on p. 456 give the very same proper image
    because their scalar point values are equal. *)
Theorem current_tangent_chart_rescale_image :
  @current_tangent_rescale R h2 n m (f b) r hr (Push m n f hLocal E hE hp) =
  Push m n F hF E hE (hPF E).
Proof.
have e : (fun x => s (f x)) = (fun x => F (d x)).
  apply: funext=> x.
  by rewrite /current_tangent_chart_rescale scalerA
    mulVf ?(lt0r_neq0 hr) ?scale1r // (addrC b (x-b)) subrK.
have hC : Local m n (fun x => s (f x)) by rewrite e.
have hP : Proper m n E (fun x => s (f x)) by rewrite e.
pose S := Push m n f hLocal E hE hp.
rewrite (@current_tangent_rescale_proper_image R n (f b) r hr h2 m S).
rewrite -(@current_lipschitz_pushforward_smooth R h2 n n m
  (Full n) (Full n) (hFull n) (hFull n) s (Im n) hSL hSS S hS (hSP S)).
rewrite (@current_tangent_lipschitz_compose R h2 m n n m E f s hLocal hSL
  hC hE hp hP hS (hSP S)).
pose hDP := @current_tangent_rescale_map_proper R m b r hr h2 m E.
pose Q := Push m m d hD E hE hDP.
have eQ : Q = E.
  rewrite /Q (@current_lipschitz_pushforward_smooth R h2 m m m
    (Full m) (Full m) (hFull m) (hFull m) d (Im m) hD hDS E hE hDP).
  rewrite -(@current_tangent_rescale_proper_image R m b r hr h2 m E).
  by rewrite /current_tangent_rescale current_tangent_fundamental_translation
    current_tangent_fundamental_dilation.
have hQ : Flat m Q by rewrite eQ.
have eC := @current_tangent_lipschitz_compose R h2 m m n m E d F hD hF
  hComp hE hDP hProperComp hQ (hPF Q).
have eQE := @current_lipschitz_pushforward_congruence R h2 m n m (Full m)
  (Full n) (hFull m) (hFull n) F (Im m) hF Q E hQ hE (hPF Q) (hPF E) eQ.
rewrite -eQE eC.
move: hC hP; rewrite e=> hC hP.
exact: current_lipschitz_pushforward_data_independent.
Qed.
End CurrentTangentChartConjugacy.
