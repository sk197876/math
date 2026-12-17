(** Federer (1969), 4.3.11, p. 449: move the compactly
    localized normal current to the source coordinates. Use
    the support restriction of 4.1.7, pp. 355–356, the normal
    image of 4.1.14, pp. 370–371, and the support-only
    inverse calculation of 4.1.15, p. 373. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  CurrentSpaces CurrentContraction CurrentContractionSupport CurrentTestContractionSupport
  CurrentSupportGeometry SmoothTestSpaces
  CurrentBoundary CurrentBoundarySupport NormalCurrentsUP NormalCurrentSmoothContraction
  IntegralCurrentUnionInclusions FlatCurrentsUP CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic
  CurrentFlatSupportSectionRecovery LipschitzUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartCurrent.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation Full a := (fun _ : E a=>True).
Local Notation hFull a := (fun (x : E a) (_:True)=>@norm_full_domain_interior R (E a) (NX a) x).
Local Notation C a d := (@current_space R h2 a (Full a) (hFull a) d).
Local Notation spt a d := (@current_support R h2 a (Full a) (hFull a) d).
Local Notation Flat a d := (@is_flat_current R h2 a d (Full a) (hFull a)).
Local Notation Norm a d := (@is_normal_current R h2 a (Full a) (hFull a) d).
Local Notation Fwd a b f hf d := (@CurrentFlatLipschitzPushforward.value R h2 a b d (Full a) (Full b)
  (hFull a) (hFull b) f (fun _ _=>Logic.I) hf).
Local Notation hFwd a b f hf d T hT := (@CurrentFlatLipschitzPushforward.laws R h2 a b d
  (Full a) (Full b) (hFull a) (hFull b) f (fun _ _=>Logic.I) hf T hT).1.
Local Notation Aux a d := (@current_smooth_space R h2 a (Full a) (hFull a) d).
Local Notation Test a d := (@current_test_space R h2 a (Full a) (hFull a) d).
Local Notation st a d := (@current_test_support R h2 a d (Full a) (hFull a)).
Local Notation inc a d := (smooth_test_inclusion (@current_smooth_space_laws R h2 a (Full a) (hFull a) d)).
Variables (Phi : E N->E m) (Psi : E m->E N).
Hypotheses (hPhi : @is_locally_metric_lipschitz R (XT N) (XT m) (Full N) Phi)
  (hPsi : @is_locally_metric_lipschitz R (XT m) (XT N) (Full m) Psi).
Variables (T : C N m) (w : Test N 0%N).
Hypothesis hNormal : Norm N m T.
Local Notation S := (@current_contraction R h2 N 0 m (Full N) (hFull N) (inc N 0%N w) T).
Local Notation W := (spt N m T `&` st N 0%N w).
Hypothesis hInverse : forall x, W x -> Psi (Phi x)=x.
Local Notation Q hS := (Fwd N m Phi hPhi m S hS).

(** Source for [slice_transverse_compact_chart_current]: the
    coordinate current and its inverse image in the finite-chart
    argument of Federer 4.3.11, p. 449. *)
Theorem slice_transverse_compact_chart_current :
  exists hS : Flat N m S,
    [ /\ Norm N m S, Norm m m (Q hS),
      spt N m S `<=` W, spt m m (Q hS) `<=` Phi @` W &
      Fwd m N Psi hPsi m (Q hS) (hFwd N m Phi hPhi m S hS)=S].
Proof.
have hSN := @normal_current_smooth_contraction R h2 N (Full N) (hFull N) 0%N m
  (inc N 0%N w) T hNormal.
pose hSF := (@normal_current_is_flat_finite_mass R h2 N m (Full N) (hFull N) S hSN).1.
have hSptS : spt N m S `<=` W.
  move=> x hx; split.
  - exact: (@current_contraction_support_subset R h2 N 0 m (Full N) (hFull N) (inc N 0%N w) T x hx).
  exact: (@current_contraction_test_support_subset R h2 N 0 m (Full N) (hFull N) w T x hx).
have hSptQ : spt m m (Q hSF) `<=` Phi @` W.
  move=> x hx; have [y hy he] := @current_flat_lipschitz_pushforward_support R h2 N m m
    (Full N) (Full m) (hFull N) (hFull m) Phi (fun _ _=>Logic.I) hPhi S hSF x hx.
  exists y; [exact: (@hSptS y hy)|exact: he].
exists hSF; split=> //.
- exact: (@current_flat_lipschitz_pushforward_normal R h2 N m m (Full N) (Full m) (hFull N) (hFull m)
    Phi (fun _ _=>Logic.I) hPhi S hSF hSN).
apply: (@current_flat_support_section_recovery R h2 N m m (Full N) (Full m) (hFull N) (hFull m)
  Phi Psi (fun _ _=>Logic.I) (fun _ _=>Logic.I) hPhi hPsi S hSF).
by move=> x hx; exact: (@hInverse x (@hSptS x hx)).
Qed.
End ChartCurrent.
