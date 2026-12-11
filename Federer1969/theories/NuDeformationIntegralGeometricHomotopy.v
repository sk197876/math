(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    Apply the ordinary straight homotopy to the corrected integral
    approximation, keeping the literal image of the uncorrected
    current and accounting for the separate correction terms. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary
  AdmissibleDeformationUP AdmissibleDeformationCurrentFacts
  AdmissibleDeformationPushforwardValue AdmissibleDeformationChainValue
  AdmissibleDeformationEndpoints IntegralGeometricDeformationCore
  NuDeformationOperatorLinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricOrdinaryHomotopy.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Variable v : X -> R.
Hypothesis hv : is_admissible_weight v.
Hypothesis hv1 : forall x, v x <= 1.
Variable f : X -> X.
Hypothesis hf : is_admissible_function v f.
Local Notation hid := (@integral_geometric_identity_admissible R n v hv hv1).
Local Notation adm p := (@is_admissible_degree_current R h2 n v p).
Local Notation Push p T hT :=
  (@admissible_degree_pushforward R h2 n n v hv f hf p T hT).
Local Notation H p T hT :=
  (@admissible_degree_deformation_chain R h2 n n v hv
    f (fun x : X => x) hf hid p T hT).

(** Source for [nu_deformation_integral_geometric_homotopy_congr]:
    the 4.2.2 homotopy of a given current in Federer, p. 397,
    depends on that actual current. *)
Local Lemma nu_deformation_integral_geometric_homotopy_congr p (T S : C p)
    (hT : adm p T) (hS : adm p S) : T = S -> H p T hT = H p S hS.
Proof.
move=> e; move: hT; rewrite e=> hT.
by rewrite (Prop_irrelevance hT hS).
Qed.

(** Source for [nu_deformation_integral_geometric_push_congr]:
    the 4.2.2 admissible image in Federer, p. 397, depends on the
    actual current. *)
Local Lemma nu_deformation_integral_geometric_push_congr p (T S : C p)
    (hT : adm p T) (hS : adm p S) : T = S -> Push p T hT = Push p S hS.
Proof.
move=> e; move: hT; rewrite e=> hT.
by rewrite (Prop_irrelevance hT hS).
Qed.

(** Source for [nu_deformation_integral_geometric_homotopy_adjusted]:
    substitute the boundary correction from Federer 4.2.26,
    pp. 423 and 429, into the ordinary homotopy identity of
    4.2.2, p. 398, for the projection on p. 410. The modular
    term is the actual nu-fold homotopy of the correcting current. *)
Lemma nu_deformation_integral_geometric_homotopy_adjusted j nu
    (R0 B : C j.+1) (Q A N : C j)
    (hR : adm j.+1 R0) (hB : adm j.+1 B)
    (hQ : adm j Q) (hA : adm j A) (hN : adm j N)
    (hQA : adm j (Q + A))
    (hX : @is_admissible_current R h2 n v j.+1 (R0 - B)) :
  bd j (R0 - B) = Q + A + N *+ nu ->
  R0 = ((bd j.+1 (H j.+1 R0 hR - H j.+1 B hB) +
      (H j N hN *+ nu + (H j Q hQ + H j A hA))) +
    (Push j.+1 R0 hR - Push j.+1 B hB)) + B.
Proof.
move=> eBd.
pose hX0 := admissible_current_degree hX.
pose hBX := admissible_current_degree (admissible_boundary_current hX).
have eX : R0 - B = (-1 : R) *: B + R0 by rewrite scaleN1r addrC.
have hXR : adm j.+1 ((-1 : R) *: B + R0) by rewrite -eX.
have ePush := @nu_admissible_pushforward_linear R h2 n n j.+1
  v hv f hf (-1) B R0 hB hR hXR.
have eChain := @nu_admissible_chain_linear R h2 n n j.+1
  v hv f (fun x => x) hf hid (-1) B R0 hB hR hXR.
have ePushX : Push j.+1 (R0 - B) hX0 = Push j.+1 R0 hR - Push j.+1 B hB.
  rewrite (nu_deformation_integral_geometric_push_congr hX0 hXR eX) ePush.
  by rewrite scaleN1r addrC.
have eChainX : H j.+1 (R0 - B) hX0 = H j.+1 R0 hR - H j.+1 B hB.
  rewrite (nu_deformation_integral_geometric_homotopy_congr hX0 hXR eX) eChain.
  by rewrite scaleN1r addrC.
have eQA : Q + A = (1 : R) *: Q + A by rewrite scale1r.
have hQA0 : adm j ((1 : R) *: Q + A) by rewrite -eQA.
have eHQA : H j (Q + A) hQA = H j Q hQ + H j A hA.
  rewrite (nu_deformation_integral_geometric_homotopy_congr hQA hQA0 eQA).
  rewrite (@nu_admissible_chain_linear R h2 n n j v hv f (fun x => x)
    hf hid 1 Q A hQ hA hQA0).
  by rewrite scale1r.
have eN : bd j (R0 - B) = (nu%:R : R) *: N + (Q + A).
  by rewrite eBd scaler_nat addrC.
have hSum : adm j ((nu%:R : R) *: N + (Q + A)) by rewrite -eN.
have eHB : H j (bd j (R0 - B)) hBX = H j N hN *+ nu + (H j Q hQ + H j A hA).
  rewrite (nu_deformation_integral_geometric_homotopy_congr hBX hSum eN).
  rewrite (@nu_admissible_chain_linear R h2 n n j v hv f (fun x => x)
    hf hid nu%:R N (Q + A) hN hQA hSum).
  by rewrite scaler_nat eHQA.
have hId := @integral_geometric_identity_pushforward R h2 n v hv hv1
  j.+1 (R0 - B) hX.
have hEq := @federer_4_2_2_homotopy_formula R h2 n n v hv f (fun x => x)
  hf hid j (R0 - B) hX.
rewrite hId in hEq.
change ((R0 - B) - Push j.+1 (R0 - B) hX0 =
  bd j.+1 (H j.+1 (R0 - B) hX0) + H j (bd j (R0 - B)) hBX) in hEq.
rewrite ePushX eChainX eHB in hEq.
have eT := congr1 (fun Y : C j.+1 =>
  Y + (Push j.+1 R0 hR - Push j.+1 B hB) + B) hEq.
by rewrite /= !subrK in eT.
Qed.
End NuGeometricOrdinaryHomotopy.
