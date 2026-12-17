(** Federer (1969), 4.3.11, p. 449: the exceptional
    coordinate boundary on the cutoff plateau comes from
    the original boundary. Boundaries in positive degree
    are those of 4.1.7, p. 355. In degree zero the boundary
    support is empty. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  CurrentSpaces CurrentPointEvaluation CurrentSupportGeometry CurrentWholeSupportClosed CurrentBoundary CurrentBoundarySupport
  CurrentContraction FlatCurrentsUP LipschitzUP SmoothTestSpaces
  CurrentFlatLipschitzPushforwardSealed AlternatingForms AlternatingZero TopCurrentAllDegreeConstancy
  SliceTransverseChartBoundary.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TopBoundary.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R a))).
Local Notation U a := (fun _ : E a=>True).
Local Notation hU a := (fun (x:E a) (_:True)=>@norm_full_domain_interior R (E a) (NX a) x).
Local Notation C a q := (@current_space R h2 a (U a) (hU a) q).
Local Notation Dt a q := (@current_test_space R h2 a (U a) (hU a) q).
Local Notation st a q := (@current_test_support R h2 a q (U a) (hU a)).
Local Notation tv a q := (@current_test_value R h2 a (U a) (hU a) q).
Local Notation spt a q := (@current_support R h2 a (U a) (hU a) q).
Local Notation Flat a q := (@is_flat_current R h2 a q (U a) (hU a)).

(** Source for [slice_transverse_boundary_support]: supporting step for the
    boundary support and the transverse family in Federer 4.3.11, pp. 448–449. *)
Definition slice_transverse_boundary_support N m : C N m->set (E N) :=
  match m as q return C N q->set (E N) with
  | 0%N => fun _=>set0
  | j.+1 => fun T=>spt N j (@current_boundary R h2 N j (U N) (hU N) T)
  end.

(** Source for [slice_transverse_boundary_support_closed]: supporting step for
    the boundary support and the transverse family in Federer 4.3.11, pp.
    448–449. *)
Lemma slice_transverse_boundary_support_closed N m (T:C N m) :
  @closed (XT N) (slice_transverse_boundary_support T).
Proof. case: m T=> [|j] T; [exact: closed0|exact: current_whole_support_closed]. Qed.

(** Source for [slice_transverse_boundary_support_subset]: supporting step for
    the boundary support and the transverse family in Federer 4.3.11, pp.
    448–449. *)
Lemma slice_transverse_boundary_support_subset N m (T:C N m) :
  slice_transverse_boundary_support T `<=` spt N m T.
Proof.
case: m T=> [|j] T x hx; first by case: hx.
exact: (@current_boundary_support_subset R h2 N j (U N) (hU N) T x hx).
Qed.

(** Source for [slice_transverse_top_boundary_carried]: supporting step for
    the boundary support and the transverse family in Federer 4.3.11, pp.
    448–449. *)
Lemma slice_transverse_top_boundary_carried m (Q:C m m) :
  @top_current_boundary_carried R h2 m Q (slice_transverse_boundary_support Q).
Proof. by case: m Q=> [|j] Q. Qed.

Variables N m : nat.
Variable (Phi : E N->E m) (Psi : E m->E N).
Hypothesis hPhi : @is_locally_metric_lipschitz R (XT N) (XT m) (U N) Phi.
Variable (T:C N m) (gamma:Dt N 0%N).
Local Notation inc := (smooth_test_inclusion (@current_smooth_space_laws R h2 N (U N) (hU N) 0%N)).
Local Notation S := (@current_contraction R h2 N 0%N m (U N) (hU N) (inc gamma) T).
Hypothesis hS : Flat N m S.
Local Notation Q := (@CurrentFlatLipschitzPushforward.value R h2 N m m (U N) (U m) (hU N) (hU m)
  Phi (fun _ _=>Logic.I) hPhi S hS).
Variable W : set (XT N).

(** Source for [slice_transverse_top_boundary_plateau]: the
    exceptional set of Federer 4.3.11, p. 449, on the part
    of the coordinate chart used for the weight. *)
Theorem slice_transverse_top_boundary_plateau :
  open W -> (forall x,W x -> tv N 0%N gamma x=@zero_form R (E N) R^o 1) ->
  (forall x,spt N m T x -> st N 0%N gamma x -> Psi (Phi x)=x) ->
  slice_transverse_boundary_support Q `&` (Psi @^-1` W)
  `<=` Phi @` (slice_transverse_boundary_support T `&` W).
Proof.
move: Phi Psi hPhi T hS W; case: m=> [|j] F G hF T0 hS0 W0 hW hOne hIn.
- by move=> x [].
exact: (@slice_transverse_chart_boundary R h2 N j F G hF T0 gamma hS0 W0 hW hOne hIn).
Qed.
End TopBoundary.
