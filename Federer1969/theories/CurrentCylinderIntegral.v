(** Federer (1969), 4.3.15, p. 455. The directional
    characterization of positive-degree locally integral
    cylinders, including the zero-boundary alternative in
    degree one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanAdditiveGroup
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentTranslations
  CurrentPushforwardBoundary CurrentPushforwardSealed CurrentTranslationChainHomotopy
  CurrentIntegrationCriterion IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentLocalClasses CurrentTangentLocalMass CurrentOrientedCylinder
  CurrentCylinderGerms CurrentCylinderTangent CurrentCylinderHomotopy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderIntegral.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation U := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation bd d := (@current_boundary R h2 n d U hU).
Local Notation spt d := (@current_support R h2 n U hU d).
Local Notation Loc d := (@is_locally_rectifiable_current R h2 n U hU d).
Local Notation Int d := (@is_locally_integral_current R h2 n U hU d).
Local Notation hRepr d T hT := (@current_tangent_locally_rectifiable_representable R h2 n d hU T hT).
Variable u : X.
Local Notation Cyl d := (@is_oriented_current_cylinder R h2 n d u).
Local Notation Tan d T hT := (@current_cylinder_tangent R h2 n d u T hT).
Local Notation Push d a := (@current_translation_pushforward R h2 n d (a*:u)).
Local Notation hRect d T hT := (@locally_integral_current_is_rectifiable R h2 n d U hU T hT).

(** The boundary germ uses the support inclusion of 4.1.7,
    p. 356, and the original local integral definition of
    4.1.24, p. 381. *)
Lemma current_cylinder_integral_boundary_locally_rectifiable j (T : C j.+1) :
  Int j.+1 T -> Loc j (bd j T).
Proof.
move=> hT x hx.
have [Q [[K hQ] hGerm]] := @hT x hx.
have hB := @integral_current_boundary_supported R h2 n U hU K j Q hQ.
exists (bd j Q); split.
  exists K; exact: integral_current_is_rectifiable_supported hB.
move=> hS.
apply: hGerm.
apply: (@current_boundary_support_subset R h2 n j U hU (T-Q) x).
by rewrite linearB.
Qed.

(** The boundary of a positive-degree cylinder is still
    invariant, by the proper pushforward boundary identity
    of Federer 4.1.7, p. 359. *)
Lemma current_cylinder_boundary j (T : C j.+1) :
  Cyl j.+1 T -> Cyl j (bd j T).
Proof.
move=> [hu hT]; split=> // a.
pose tau := @euclidean_translation R n (a*:u).
pose image := (fun (x : X) (_ : U x) => Logic.I).
pose hP := @current_translation_proper R h2 n j.+1 (a*:u) T.
pose hQ := @current_translation_proper R h2 n j (a*:u) (bd j T).
pose hB := @current_pushforward_boundary_proper R h2 n n j U U hU T tau image hP.
have hEq := @current_pushforward_boundary R h2 n n j U U hU hU
  T tau image (@current_translation_smooth R n (a*:u)) hP.
change (bd j (Push j.+1 a T) =
  @CurrentPushforward.value R h2 n n j U U hU hU (bd j T) tau image
    (@current_translation_smooth R n (a*:u)) hB) in hEq.
rewrite (Prop_irrelevance hB hQ) hT in hEq.
exact: esym hEq.
Qed.

(** Source for [federer_4_3_15_integral_one]: the degree-one
    case of Federer 4.3.15, p. 455. The boundary current has
    degree zero, so its invariant support is empty. Conversely
    both chains in the translation homotopy of 4.1.9, p. 363,
    vanish under the printed hypotheses. *)
Theorem federer_4_3_15_integral_one (T : C 1) (hT : Int 1 T) :
  N u = 1 ->
  (Cyl 1 T <-> (Tan 1 T (hRepr 1 T (hRect 1 T hT)) /\ bd 0 T = 0)).
Proof.
move=> hu.
pose hR := hRect 1 T hT.
pose hRep := hRepr 1 T hR.
have hB := current_cylinder_integral_boundary_locally_rectifiable hT.
split.
- move=> hC; split; first exact: (@current_cylinder_rectifiable_tangent R h2 n 1 u T hRep
    (ltn0Sn 0) hR hC).
  exact: (@current_cylinder_locally_rectifiable_zero R h2 n u (bd 0 T)
    hB (current_cylinder_boundary hC)).
move=> [hW hZero]; split=> // a.
have hH := @current_translation_positive_homotopy R h2 n (a*:u) 0 T.
rewrite (@current_cylinder_translation_chain_tangent R h2 n 1 u a T hRep hW)
  hZero (@current_cylinder_translation_chain_zero R h2 n 0 u a) linear0 add0r
  in hH.
by apply/eqP; rewrite -subr_eq0 hH.
Qed.

(** Source for [federer_4_3_15_integral_positive]: the
    degrees at least two in the criterion of Federer 4.3.15,
    p. 455. Both conditions use the actual orientation
    and the actual variation of 4.1.7, pp. 357–358. *)
Theorem federer_4_3_15_integral_positive j (T : C j.+2) (hT : Int j.+2 T) :
  N u = 1 ->
  let hB := current_cylinder_integral_boundary_locally_rectifiable hT in
  (Cyl j.+2 T <->
    (Tan j.+2 T (hRepr j.+2 T (hRect j.+2 T hT)) /\
      Tan j.+1 (bd j.+1 T) (hRepr j.+1 (bd j.+1 T) hB))).
Proof.
move=> hu hB.
pose hR := hRect j.+2 T hT.
pose hRep := hRepr j.+2 T hR.
pose hRepB := hRepr j.+1 (bd j.+1 T) hB.
split.
- move=> hC; split.
  - exact: (@current_cylinder_rectifiable_tangent R h2 n j.+2 u T hRep (ltn0Sn j.+1) hR hC).
  exact: (@current_cylinder_rectifiable_tangent R h2 n j.+1 u (bd j.+1 T)
    hRepB (ltn0Sn j) hB (current_cylinder_boundary hC)).
move=> [hW hWB]; split=> // a.
have hH := @current_translation_positive_homotopy R h2 n (a*:u) j.+1 T.
rewrite (@current_cylinder_translation_chain_tangent R h2 n j.+2 u a T hRep hW)
  (@current_cylinder_translation_chain_tangent R h2 n j.+1 u a (bd j.+1 T) hRepB hWB)
  linear0 add0r in hH.
by apply/eqP; rewrite -subr_eq0 hH.
Qed.
End CurrentCylinderIntegral.
