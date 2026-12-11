(** Federer (1969), 4.2.25, p. 421, assertion (e):

      "We see from 4.1.31 and 4.2.16 that if B is a connected m
      dimensional submanifold of class 1 of R^n, zeta is an
      m-vectorfield orienting B and the current
      (H^m restricted to B) wedge zeta is normal, then this current
      is integral and indecomposable."

    Conventions.  An m-vectorfield orienting B is defined in 4.1.31,
    p. 389, "Assuming m > 0"; hence m = j + 1 here.  The current
    (H^m restricted to B) wedge zeta is the current gamma wedge xi of
    4.1.7, pp. 357-358, which presupposes that H^m(B cap K) < oo for
    every compact subset K of R^n (zeta has length 1); this is the
    hypothesis of 4.1.31(1), p. 389.  It is kept as a hypothesis, and
    T is any current with the action of (H^m restricted to B) wedge
    zeta (it is unique, 4.1.31).

    Proof.  T is integral by 4.1.31(1) and 4.2.16(2)
    (IndecomposableSubmanifoldIntegral.v).  Suppose Q in I_m(R^n),
    Q != 0 != T - Q and N(T) = N(Q) + N(T - Q).  Let D = T - Q.  By
    subadditivity M(T) = M(Q) + M(D) and M(dT) = M(dQ) + M(dD), hence
    (IndecomposableSubmanifoldPart.v) spt Q, spt D c spt T c Clos B
    and spt dQ, spt dD c spt dT c R^n ~ B (4.1.31(1)).  If spt Q does
    not meet B, then spt(D - T) = spt Q c R^n ~ B and M(T) <= M(D),
    hence M(Q) = 0; similarly if spt D does not meet B.  Otherwise
    4.1.31(2), with its postscript for Gamma in R_m^loc, applied to Q
    and D on the connected manifold B gives nonzero integers k and l
    with spt(Q - kT) and spt(D - lT) in R^n ~ B, hence M(Q) >= |k|
    M(T) >= M(T) and M(D) >= M(T); thus M(T) = 0, contrary to
    B c spt T. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms
  CurrentSpaces CurrentIntegrationCriterion CurrentBoundary
  CurrentSupportGeometry CurrentSupportNegate
  CurrentSupportExtensionality CurrentWholeSupportClosed CurrentMassSealed
  CurrentMassBasic CurrentMassZeroDetection CurrentVariationSubadditive
  FlatCurrentsUP NormalCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentInclusions IntegralCurrentLocalClasses HausdorffMeasure
  EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationBoundary
  SubmanifoldComponentConstancyUP SubmanifoldComponentIntegerConstancy
  SubmanifoldOrientedGermSupport IndecomposableCurrentStatement
  IndecomposableCurrentNormalMass IndecomposableCurrentObservation
  IndecomposableSubmanifoldPart IndecomposableSubmanifoldClosure
  IndecomposableSubmanifoldOrientation IndecomposableSubmanifoldIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_coefficient_ge1]: Federer 4.1.31(2),
    p. 390, postscript: "r is an integer in case Gamma in
    R_m^loc(U)"; a nonzero integer k satisfies 1 <= |k|.  Supporting
    lemma for 4.2.25(e), p. 421. *)
Lemma submanifold_coefficient_ge1 (R : realType) (k : int) :
  k != 0 -> 1 <= `|k%:~R : R|.
Proof.
case: k=> [[|p]|p] // _; first by rewrite -pmulrn normr_nat ler1n.
by rewrite NegzE mulrNz normrN -pmulrn normr_nat ler1n.
Qed.

Section IndecomposableSubmanifoldTheorem.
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
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd p T := (@current_boundary R h2 n p Full hFull T).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation VT p :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n p)).

Section Fixed.
Variable j : nat.
Local Notation m := j.+1.
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Variable zeta : BT -> VT m.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Hypothesis hConn : @connected XT B.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
Hypothesis hFinite : forall K : set XT, compact K -> K `<=` Full ->
  (@hausdorff_measure R XT m (B `&` K) < +oo)%E.
Variable T : C m.
Hypothesis hT :
  @is_submanifold_orientation_current R h2 n m Full hFull B zeta T.
Hypothesis hNormal : @is_normal_current R h2 n Full hFull m T.

(** Source for [submanifold_part_coefficient]: Federer 4.1.31(2),
    p. 389, with the postscript on p. 390, "r is an integer in case
    Gamma in R_m^loc(U)", for Gamma = P in I_m(R^n) with spt P c spt T
    and spt dP c spt dT, on the connected manifold B (C = B): if spt P
    meets B, then spt(P - k T) c R^n ~ B for a nonzero integer k.
    Supporting lemma for 4.2.25(e), p. 421. *)
Lemma submanifold_part_coefficient (P : C m) (x : X) :
  integral m P -> spt m P `<=` spt m T ->
  spt j (bd j P) `<=` spt j (bd j T) -> B x -> spt m P x ->
  exists k : int, k != 0 /\ spt m (P - k%:~R *: T) `<=` ~` B.
Proof.
move=> hP hPT hbP hx hxP.
have hC : @connected_component XT B x = B.
  apply/seteqP; split; first exact: connected_component_sub.
  exact: (@connected_component_max XT B B x hx (@subset_refl _ B) hConn).
have hLI := @global_integral_current_is_local R h2 n m Full hFull P hP.
have hLocalRect :=
  @locally_integral_current_is_rectifiable R h2 n m Full hFull P hLI.
have hLocal := @locally_integral_flat_current_is_locally_flat R h2 n m
  Full hFull P (@locally_rectifiable_current_is_integral_flat R h2 n m
    Full hFull P hLocalRect).
have hTr : @is_integration_representable_current R h2 n m Full hFull T :=
  hNormal.1.1.
have hcl : @closed XT (spt m P `\` B).
  apply: (submanifold_closure_difference_closed hB).
    exact: (@current_whole_support_closed R h2 n m hFull P).
  move=> y hy.
  exact: (submanifold_orientation_support_closure hB hZeta hFinite hT hTr
    (hPT y hy)).
have hExtraneous : @closed (subspace (Full : set XT)) (spt m P `\` B).
  by apply/closed_subspaceP; exists (spt m P `\` B).
have hBdT := @submanifold_orientation_current_boundary_support R h2 n j
  Full hFull B zeta (fun _ _ => I) hB hFinite hZeta T hT.
have hBoundary : spt j (bd j P) `<=` Full `\` B.
  by move=> y hy; exact: hBdT y (hbP y hy).
have hMeet : exists y, @connected_component XT B x y /\ spt m P y.
  by exists x; split=> //; exact: connected_component_refl.
have hK := @submanifold_component_signed_integer_constancy R h2 n j Full
  hFull B (fun _ _ => I) hB x P hLocal hLocalRect hExtraneous hBoundary
  hMeet.
rewrite hC in hK.
have [k [hk hGerm]] := hK zeta hZeta.
have hSupp := (@submanifold_oriented_germ_support_iff R h2 n m Full hFull B
  (fun _ _ => I) hB zeta hZeta P T hT k%:~R).1 hGerm.
by exists k; split=> // y hy; exact: (hSupp y hy).2.
Qed.

(** Source for [submanifold_orientation_indecomposable]: Federer
    4.2.25, p. 421, assertion (e), second conclusion: the normal
    current (H^m restricted to B) wedge zeta is indecomposable, "from
    4.1.31 and 4.2.16".  The integrality is
    [submanifold_orientation_integral]. *)
Lemma submanifold_orientation_indecomposable :
  @is_indecomposable_current R h2 n m T.
Proof.
have hTi := submanifold_orientation_integral hB hZeta hFinite hT hNormal.
split=> //; case=> Q [hQ hQ0 hD0 hN].
pose D := T - Q.
have hDi : integral m D := indecomposable_integral_sub hTi hQ.
have hbi (A : C m) : integral m A -> integral j (bd j A).
  by case=> K hK; exists K; exact: integral_current_boundary_supported.
have eT := indecomposable_mass_real hTi.
have eQ := indecomposable_mass_real hQ.
have eD := indecomposable_mass_real hDi.
have ebT := indecomposable_mass_real (hbi T hTi).
have ebQ := indecomposable_mass_real (hbi Q hQ).
have ebD := indecomposable_mass_real (hbi D hDi).
have [_ e] := (indecomposable_part_real Q hTi).1 (conj hQ hN).
rewrite !indecomposable_normal_mass_split // -/D in e.
have hQD : Q + D = T by rewrite /D addrC subrK.
have hDQ : D + Q = T by rewrite /D subrK.
have hbQD : bd j T = bd j Q + bd j D by rewrite -hQD; exact: linearD.
have hbDQ : bd j T = bd j D + bd j Q by rewrite hbQD addrC.
have hs1 : fine (M m T) <= fine (M m Q) + fine (M m D).
  have := @current_mass_subadditive R h2 n m Full hFull Q D.
  by rewrite hQD eT eQ eD -EFinD lee_fin.
have hs2 : fine (M j (bd j T)) <= fine (M j (bd j Q)) + fine (M j (bd j D)).
  have := @current_mass_subadditive R h2 n j Full hFull (bd j Q) (bd j D).
  by rewrite -hbQD ebT ebQ ebD -EFinD lee_fin.
have eM : fine (M m T) = fine (M m Q) + fine (M m D) by lra.
have eB : fine (M j (bd j T)) = fine (M j (bd j Q)) + fine (M j (bd j D)).
  by lra.
have hfin (p : nat) (A : C p) (r : R) : M p A = r%:E -> (M p A < +oo)%E.
  by move=> ->; exact: ltry.
have hPart (p : nat) (A A' : C p) (S : C p) (a a' s : R) :
    M p A = a%:E -> M p A' = a'%:E -> M p S = s%:E -> A + A' = S ->
    s = a + a' -> spt p A `<=` spt p S.
  move=> hA hA' hS hAS hs; rewrite -hAS.
  apply: submanifold_part_support; [exact: hfin hA|exact: hfin hA'|].
  by rewrite hAS hS hA hA' hs EFinD.
have hQT := hPart _ _ _ _ _ _ _ eQ eD eT hQD eM.
have hDT := hPart _ _ _ _ _ _ _ eD eQ eT hDQ (etrans eM (addrC _ _)).
have hbQT := hPart _ _ _ _ _ _ _ ebQ ebD ebT (esym hbQD) eB.
have hbDT := hPart _ _ _ _ _ _ _ ebD ebQ ebT (esym hbDQ)
  (etrans eB (addrC _ _)).
have hTf : (M m T < +oo)%E := hfin _ _ _ eT.
have hge0 (p : nat) (A : C p) : 0 <= fine (M p A).
  exact: fine_ge0 (current_mass_nonnegative _).
have hzero (A : C m) : fine (M m A) = 0 -> M m A = (fine (M m A))%:E ->
    A = 0.
  move=> h0 hA; apply: current_mass_zero_implies_zero.
  by rewrite hA h0.
have hlow (S : C m) (k : R) : M m S = (fine (M m S))%:E ->
    spt m (S - k *: T) `<=` ~` B ->
    `|k| * fine (M m T) <= fine (M m S).
  move=> hS hsp.
  have := submanifold_orientation_mass_lower hB hZeta hFinite hT hTf hsp.
  by rewrite eT hS -EFinM lee_fin.
case: (pselect (exists x, B x /\ spt m Q x))=> [[x [hx hxQ]]|hQB];
  last first.
  have hsp : spt m (D - 1 *: T) `<=` ~` B.
    have -> : D - 1 *: T = - Q by rewrite scale1r /D addrAC subrr add0r.
    rewrite (@current_support_negate R h2 n m Full hFull Q).
    by move=> y hyQ hBy; apply: hQB; exists y.
  have := hlow D 1 eD hsp; rewrite normr1 mul1r=> hle.
  apply: hQ0; apply: hzero eQ.
  by have := hge0 _ Q; lra.
case: (pselect (exists x, B x /\ spt m D x))=> [[y [hy hyD]]|hDB];
  last first.
  have hsp : spt m (Q - 1 *: T) `<=` ~` B.
    have -> : Q - 1 *: T = - D.
      by rewrite scale1r /D opprB addrC.
    rewrite (@current_support_negate R h2 n m Full hFull D).
    by move=> z hzD hBz; apply: hDB; exists z.
  have := hlow Q 1 eQ hsp; rewrite normr1 mul1r=> hle.
  apply: hD0; apply: hzero eD.
  by have := hge0 _ D; lra.
have [k [hk hkS]] := submanifold_part_coefficient hQ hQT hbQT hx hxQ.
have [l [hl hlS]] := submanifold_part_coefficient hDi hDT hbDT hy hyD.
have h1 := hlow Q _ eQ hkS.
have h2' := hlow D _ eD hlS.
have hk1 := submanifold_coefficient_ge1 R hk.
have hl1 := submanifold_coefficient_ge1 R hl.
have ht := hge0 _ T.
have hka : fine (M m T) <= `|k%:~R : R| * fine (M m T) by rewrite ler_peMl.
have hla : fine (M m T) <= `|l%:~R : R| * fine (M m T) by rewrite ler_peMl.
move: h1 h2' hka hla; set a := `|_| * _; set b := `|_| * _=> h1 h2' hka hla.
have hT0 : T = 0 by apply: hzero eT; lra.
have hxT := submanifold_orientation_support_contains hB hZeta hFinite hT hx.
rewrite hT0 in hxT.
exact: ((@current_empty_support_iff_zero R h2 n m Full hFull 0).2 erefl x
  hxT).
Qed.
End Fixed.

(** Source for [submanifold_indecomposable_statement]: Federer 4.2.25,
    p. 421, assertion (e), "if B is a connected m dimensional
    submanifold of class 1 of R^n, zeta is an m-vectorfield orienting
    B and the current (H^m restricted to B) wedge zeta is normal, then
    this current is integral and indecomposable", for m = j + 1
    (4.1.31, p. 389, "Assuming m > 0"), with the hypothesis
    H^m(B cap K) < oo for compact K under which (H^m restricted to B)
    wedge zeta is defined (4.1.7, pp. 357-358; 4.1.31(1), p. 389).
    Definition. *)
Definition submanifold_indecomposable_statement : Prop :=
  forall (j : nat) (B : set X)
    (zeta : [the topologicalType of set_type (B : set XT)] -> VT j.+1)
    (T : C j.+1),
  @is_euclidean_submanifold R n j.+1 1 B -> @connected XT B ->
  @is_submanifold_orienting_field R h2 n j.+1 B zeta ->
  (forall K : set XT, compact K ->
    (@hausdorff_measure R XT j.+1 (B `&` K) < +oo)%E) ->
  @is_submanifold_orientation_current R h2 n j.+1 Full hFull B zeta T ->
  @is_normal_current R h2 n Full hFull j.+1 T ->
  integral j.+1 T /\ @is_indecomposable_current R h2 n j.+1 T.

(** Source for [federer_4_2_25_submanifold]: Federer 4.2.25, p. 421,
    assertion (e), "We see from 4.1.31 and 4.2.16 that if B is a
    connected m dimensional submanifold of class 1 of R^n, zeta is an
    m-vectorfield orienting B and the current (H^m restricted to B)
    wedge zeta is normal, then this current is integral and
    indecomposable." *)
Theorem federer_4_2_25_submanifold : submanifold_indecomposable_statement.
Proof.
move=> j B zeta T hB hConn hZeta hF hT hNormal.
have hFinite : forall K : set XT, compact K -> K `<=` Full ->
    (@hausdorff_measure R XT j.+1 (B `&` K) < +oo)%E.
  by move=> K hK _; exact: hF K hK.
have hI := submanifold_orientation_integral hB hZeta hFinite hT hNormal.
have hJ := submanifold_orientation_indecomposable hB hConn hZeta hFinite hT
  hNormal.
by split.
Qed.
End IndecomposableSubmanifoldTheorem.
