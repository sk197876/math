(** Federer (1969), 4.2.25, p. 421, assertion (d):

      "For every indecomposable T in I_1(R^n) there exists a function
      f : R -> R^n such that
        Lip(f) <= 1,  f#[0, M(T)] = T,  f|{t : 0 <= t < M(T)} is
        univalent;
      moreover dT = 0 if and only if f(0) = f[M(T)]."

    Here f#[0, M(T)] is the current (f o p)#[0, M(T)] with the
    coordinate p : R^1 -> R ([indecomposable_path]); M(T) < oo for T in
    I_1(R^n), and M(T) is used as the real number fine M(T).

    Proof.  If T = 0, then M(T) = 0 and every constant f will do.  If
    T != 0, then IndecomposableCurveRepresentation.v gives an arc
    (f, L) with T = f#[0, L] and M(T) = L.  If f(s) = f(t) with
    0 <= s < t < M(T), then C = f#[s, t] satisfies dC = 0 and
    T = C + A with A = f#[0, s] + f#[t, M(T)]; since
    M(T) <= M(C) + M(A) <= (t - s) + (M(T) - t + s) = M(T), the currents
    C and A = T - C are nonzero and N(T) = N(C) + N(T - C), contrary to
    the indecomposability of T.  Finally
    dT = delta_f(M(T)) - delta_f(0) (4.1.14, p. 371), and distinct
    points have distinct Dirac currents (4.1.7, p. 357). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  AlternatingZero CurrentCoefficientNorms CurrentZeroCovectorMaps
  SmoothCompactSet SmoothFunctionSupport CurrentSpaces CurrentBoundary
  CurrentPointEvaluation CurrentDirac DiracCurrentBounds
  CurrentSupportGeometry CurrentBoundedNeighbourhoodTest CurrentMassSealed
  CurrentMassBasic CurrentMassFiniteAlgebra CurrentVariationSubadditive
  CurrentSliceFlatLength NormalCurrentsUP IntegralCurrentClassesUP
  IndecomposableCurrentStatement IndecomposableCurrentNormalMass
  IndecomposableCurrentObservation
  IndecomposableCurveSegment IndecomposableCurvePath
  IndecomposableCurveMerge IndecomposableCurveBoundaryTest
  IndecomposableCurveRepresentation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableCurveTheorem.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation DT0 := (@current_test_space R h2 n Full hFull 0%N).
Local Notation action0 := (@current_value R h2 n Full hFull 0%N).
Local Notation ev := (@current_test_value R h2 n Full hFull 0%N).
Local Notation coef psi x := (zero_form_value (ev psi x)).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation N p T := (@current_normal_mass R h2 n Full hFull p T).
Local Notation nm p T := (@indecomposable_normal_mass R h2 n p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation delta x := (@dirac_current R h2 n Full hFull x).
Local Notation tspt g := (@current_test_support R h2 n 0%N Full hFull g).
Local Notation path := (@indecomposable_path R h2 n).
Local Notation plip := (@indecomposable_path_lipschitz R n).

(** Source for [indecomposable_curve_statement]: Federer 4.2.25,
    p. 421, (d): "For every indecomposable T in I_1(R^n) there exists a
    function f : R -> R^n such that Lip(f) <= 1, f#[0, M(T)] = T,
    f|{t : 0 <= t < M(T)} is univalent; moreover dT = 0 if and only if
    f(0) = f[M(T)]", with M(T) the real number fine M(T).
    Definition. *)
Definition indecomposable_curve_statement : Prop :=
  forall T : C 1%N, is_indecomposable_current T ->
  exists f : R -> X,
    [/\ forall s t, NX (f s - f t) <= `|s - t|,
      path f 0 (fine (M 1%N T)) = T,
      forall s t, 0 <= s < fine (M 1%N T) -> 0 <= t < fine (M 1%N T) ->
        f s = f t -> s = t &
      bd 0%N T = 0 <-> f 0 = f (fine (M 1%N T))].

(** Source for [indecomposable_dirac_injective]: delta_x = delta_y
    only if x = y, Federer 4.1.7, p. 357 (delta_x(phi) = phi(x)), with
    a test function equal to 1 at x and vanishing near y. *)
Lemma indecomposable_dirac_injective (x y : X) : delta x = delta y -> x = y.
Proof.
move=> hxy; apply: contrapT=> hne.
pose Ex : set XT := [set` [:: x]].
pose Ey : set XT := [set` [:: y]].
have hEx : compact Ex by apply: finite_compact; exact: finite_seq.
have hEy : compact Ey by apply: finite_compact; exact: finite_seq.
have hO : open (~` Ey) :=
  closed_openC (compact_closed (@metric_hausdorff R XT) hEy).
pose KE := @Build_smooth_compact_set R X NX hNX Full Ex
  (fun _ _ => Logic.I) hEx.
have hsub : smooth_compact_carrier KE `<=` ~` Ey.
  move=> z hz hzy; apply: hne.
  have e1 : z = x by apply/eqP; rewrite -mem_seq1.
  have e2 : z = y by apply/eqP; rewrite -mem_seq1.
  by rewrite -e1 -e2.
have [g [hg1 [_ hg3]]] :=
  @current_bounded_neighbourhood_test_exists R h2 n KE (~` Ey) hO hsub.
have h1 : coef g x = 1 by rewrite (hg3 x (mem_head x [::])) zero_formK.
have h0 : coef g y = 0.
  apply: indecomposable_test_outside=> hy.
  by have := hg1 y hy; apply; exact: mem_head.
have := congr1 (fun S => action0 S g) hxy.
rewrite /= !dirac_current_evaluation h1 h0.
by move/eqP; rewrite oner_eq0.
Qed.

(** Source for [indecomposable_curve_univalent_lt]: if T = f#[0, L] is
    indecomposable, Lip(f) <= 1 and M(T) = L, then f(s) != f(t) for
    0 <= s < t < L, Federer 4.2.25, p. 421 (else f#[s, t] would be a
    nonzero part of T in the sense of 4.2.25, p. 420). *)
Lemma indecomposable_curve_univalent_lt (T : C 1%N) (f : R -> X)
    (L s t : R) :
  is_indecomposable_current T -> plip f 1 -> T = path f 0 L ->
  M 1%N T = L%:E -> 0 <= s -> s < t -> t < L -> f s = f t -> False.
Proof.
move=> [hT hNo] hf hTe hM hs hst htL hfst.
have hpI a b : integral 1%N (path f a b) :=
  @indecomposable_path_integral R h2 n f 1 a b hf.
have hpM a b : a <= b -> fine (M 1%N (path f a b)) <= b - a.
  move=> hab.
  have h := @indecomposable_path_mass R h2 n f 1 a b hf.
  move: h; rewrite (indecomposable_mass_real (hpI a b)) lee_fin mul1r.
  by rewrite ger0_norm // subr_ge0.
have hsub (A B : C 1%N) : integral 1%N A -> integral 1%N B ->
    fine (M 1%N (A + B)) <= fine (M 1%N A) + fine (M 1%N B).
  move=> hA hB.
  have h := current_mass_subadditive A B.
  move: h.
  rewrite (indecomposable_mass_real (indecomposable_integral_add hA hB)).
  by rewrite (indecomposable_mass_real hA) (indecomposable_mass_real hB)
    -EFinD lee_fin.
have hz : fine (M 1%N (0 : C 1%N)) = 0.
  by rewrite (@current_mass_zero R h2 n 1%N Full hFull).
have hz0 : fine (M 0%N (0 : C 0%N)) = 0.
  by rewrite (@current_mass_zero R h2 n 0%N Full hFull).
pose Cc := path f s t.
pose A := path f 0 s + path f t L.
have hCI : integral 1%N Cc := hpI s t.
have hAI : integral 1%N A := indecomposable_integral_add (hpI _ _) (hpI _ _).
have hTCA : T = Cc + A.
  rewrite hTe /Cc /A -(@indecomposable_path_add R h2 n f 0 s L).
  rewrite -(@indecomposable_path_add R h2 n f s t L).
  by rewrite addrCA.
have hTC : T - Cc = A by rewrite hTCA addrC addKr.
have hL : fine (M 1%N T) = L by rewrite hM.
have hMC : fine (M 1%N Cc) <= t - s := hpM s t (ltW hst).
have hMA : fine (M 1%N A) <= s + (L - t).
  apply: le_trans (hsub _ _ (hpI _ _) (hpI _ _)) _.
  have h1 := hpM 0 s hs.
  have h3 := hpM t L (ltW htL).
  lra.
have hMT : fine (M 1%N T) <= fine (M 1%N Cc) + fine (M 1%N A).
  by rewrite hTCA; exact: hsub hCI hAI.
have hbC : bd 0%N Cc = 0.
  rewrite /Cc (@indecomposable_path_boundary R h2 n f 1 s t hf) hfst.
  by rewrite subrr.
have hlin : bd 0%N (T - Cc) = bd 0%N T - bd 0%N Cc by exact: linearB.
have hbA : bd 0%N A = bd 0%N T by rewrite -hTC hlin hbC subr0.
have hC0 : Cc <> 0.
  by move=> h0; move: hMT; rewrite h0 hz hL; lra.
have hA0 : T - Cc <> 0.
  by rewrite hTC=> h0; move: hMT; rewrite h0 hz hL; lra.
have hsC : nm 1%N Cc = fine (M 1%N Cc) + fine (M 0%N (bd 0%N Cc)) :=
  indecomposable_normal_mass_split hCI.
have hsA : nm 1%N A = fine (M 1%N A) + fine (M 0%N (bd 0%N A)) :=
  indecomposable_normal_mass_split hAI.
have hsT := indecomposable_normal_mass_split hT.
have hle : nm 1%N Cc + nm 1%N (T - Cc) <= nm 1%N T.
  rewrite hTC hsC hsA hsT hbC hbA hz0 hL.
  lra.
have [_ e] := indecomposable_part_of_le hT hCI hle.
apply: hNo; exists Cc.
by split; [exact: hCI | exact: hC0 | exact: hA0 | exact: e].
Qed.

(** Source for [federer_4_2_25_curve]: Federer 4.2.25, p. 421, (d):
    "For every indecomposable T in I_1(R^n) there exists a function
    f : R -> R^n such that Lip(f) <= 1, f#[0, M(T)] = T,
    f|{t : 0 <= t < M(T)} is univalent; moreover dT = 0 if and only if
    f(0) = f[M(T)]"; the proof is in the file header. *)
Theorem federer_4_2_25_curve : indecomposable_curve_statement.
Proof.
move=> T hInd.
have hT := hInd.1.
case: (pselect (T = 0))=> [->|hT0].
  have hz : fine (M 1%N (0 : C 1%N)) = 0.
    by rewrite (@current_mass_zero R h2 n 1%N Full hFull).
  exists (fun _ => 0); rewrite hz; split.
  - by move=> s t; rewrite subrr inner_norm0.
  - exact: (@indecomposable_path_point R h2 n _ 0).
  - by move=> s t /andP [hs0 hs1]; lra.
  - by split=> // _; exact: linear0.
have [c [hc hTe hM]] := indecomposable_curve_representation hInd hT0.
have hL : fine (M 1%N T) = c.2 by rewrite hM.
have [hc0 hcL _ _] := hc.
exists c.1; rewrite hL; split.
- by move=> s t; have [_ h] := hcL; have := h s t; rewrite mul1r.
- by rewrite hTe.
- move=> s t /andP [hs0 hsL] /andP [ht0 htL] hst.
  case: (ltgtP s t)=> [hlt|hlt|//]; exfalso.
    exact: (indecomposable_curve_univalent_lt hInd hcL hTe hM hs0 hlt htL
      hst).
  exact: (indecomposable_curve_univalent_lt hInd hcL hTe hM ht0 hlt hsL
    (esym hst)).
- rewrite hTe (@indecomposable_path_boundary R h2 n c.1 1 0 c.2 hcL).
  split=> [h|->]; last by rewrite subrr.
  by apply: esym; apply: indecomposable_dirac_injective; exact: subr0_eq h.
Qed.
End IndecomposableCurveTheorem.
