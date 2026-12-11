(** Federer (1969), 4.3.1, p. 436, bottom: "if g : U -> R^n is another
    locally Lipschitzian map, h is the affine homotopy from f to g,
    sigma is as in 4.1.14 and T is normal, then
      g#(T restricted psi) - f#(T restricted psi) =
        h#([0,1] x boundary(T restricted psi)),
      M[g#(T restricted psi) - f#(T restricted psi)] <=
        ||boundary(T restricted psi)||(|g - f| sigma^(n-1))
    whenever psi in D^(m-n)(U), because D_(n+1)(R^n) = {0}".
    We write n = j + 1 and m = k + n.  The chain h#([0,1] x S) is the
    affine chain of 4.1.14, p. 371 ([CurrentLipschitzAffineChain]),
    and sigma is a continuous function on U with ||Df(x)|| <= sigma(x)
    and ||Dg(x)|| <= sigma(x) for L^N almost all x in U (4.1.14, p. 371).
    The identity holds for every flat T; the mass estimate needs only
    M(boundary(T restricted psi)) < infinity, which holds for normal T.
    The file also proves the resulting bound for the functional
    [T restricted g^# phi - T restricted f^# phi](psi). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormClassOneUP InnerNorm
  HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms LipschitzUP
  CurrentCoefficientNorms
  SmoothTestSpaces CurrentDomain CurrentSpaces CurrentContraction
  CurrentBoundary CurrentAboveDimension CurrentMassUP CurrentMassSealed
  CurrentFiniteMassRepresentation CurrentIntegrationCriterion
  NormalisedCurrentSealed
  SummableRealFunctionUP MeasureIntegralBounds FlatCurrentsUP
  FlatCurrentBoundary CurrentLocallyFlatBoundary FlatCurrentUnion
  CurrentCompactMajorantApproximationUP
  CurrentFlatLipschitzPushforwardSealed CurrentLipschitzAffineChainSealed
  CurrentLipschitzAffineChainBasic CurrentLipschitzAffineChainMass
  CurrentLipschitzAffineHomotopyFormula MapSliceTopAction MapSliceImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceHomotopy.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N j k:nat.
Local Notation n:=j.+1.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Variables f g:X->Y.
Hypothesis hFLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U f.
Hypothesis hGLocal:@is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U g.
Local Notation hImage:=(fun (x:X) (_:U x)=>I).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation CY d:=(@current_space R h2 n Full hFull d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation inc d:=(smooth_test_inclusion
  (@current_smooth_space_laws R h2 N U hU d)).
Local Notation contract psi T:=
  (@current_contraction R h2 N k n U hU (inc k psi) T).
Local Notation bd:=(@current_boundary R h2 N j U hU).
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).

(** Source for [map_slice_boundary_contraction_flat]: the boundary of
    the flat chain T restricted psi is flat, Federer 4.3.1, p. 436,
    through 4.1.17, p. 374.  Supporting lemma. *)
Lemma map_slice_boundary_contraction_flat (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (psi:DT k):
  @is_flat_current R h2 N j U hU (bd (contract psi T)).
Proof.
exact:(@flat_current_boundary R h2 N j U hU (contract psi T)
  (map_slice_contraction_flat psi hT)).
Qed.

(** Source for [map_slice_homotopy_chain]: the current
    h#([0,1] x boundary(T restricted psi)) of Federer 4.3.1, p. 436,
    where h is the affine homotopy from f to g.  Definition: the affine
    chain of 4.1.14, p. 371, of the flat chain boundary(T restricted
    psi); every segment lies in R^n. *)
Definition map_slice_homotopy_chain (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (psi:DT k):CY (1+j):=
  @CurrentLipschitzAffineChain.value R h2 N n j U Full hU hFull f g hFLocal
    hGLocal (bd (contract psi T)) (map_slice_boundary_contraction_flat hT psi)
    (fun _ _ _ _=>I).

(** Source for [federer_4_3_1_homotopy_image]: "g#(T restricted psi) -
    f#(T restricted psi) = h#([0,1] x boundary(T restricted psi))
    whenever psi in D^(m-n)(U), because D_(n+1)(R^n) = {0}", Federer
    4.3.1, p. 436.  Direct formalisation, for every flat T (the book
    assumes T normal). *)
Theorem federer_4_3_1_homotopy_image (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (psi:DT k):
  @map_slice_image R h2 N n k U hU g hGLocal T hT psi-
  @map_slice_image R h2 N n k U hU f hFLocal T hT psi=
  map_slice_homotopy_chain hT psi.
Proof.
have hFormula:=@current_lipschitz_affine_homotopy_positive_formula R h2 N n
  U Full hU hFull f g hImage hImage hFLocal hGLocal j (contract psi T)
  (map_slice_contraction_flat psi hT) (fun _ _ _ _=>I).
rewrite /map_slice_image hFormula.
have hZero:=@current_above_dimension R h2 n j.+2 (ltnSn _) Full hFull
  (@CurrentLipschitzAffineChain.value R h2 N n j.+1 U Full hU hFull f g
    hFLocal hGLocal (contract psi T) (map_slice_contraction_flat psi hT)
    (fun _ _ _ _=>I)).
rewrite hZero linear0 add0r.
exact:current_lipschitz_affine_chain_proof_independent.
Qed.

Variable sigma:X->R^o.
Hypothesis hSigma:norm_class_zero NX (fun t:R^o=>`|t|) U sigma.
Hypothesis hFMajorant:@is_current_ae_differential_majorant R N n U f sigma.
Hypothesis hGMajorant:@is_current_ae_differential_majorant R N n U g sigma.
Local Notation weight:=(real_total_integrand
  (fun x:current_domain R N U=>
    (NY (g (set_val x)-f (set_val x))*(sigma (set_val x))^+j)%R)).

(** Source for [federer_4_3_1_homotopy_mass]: "M[g#(T restricted psi) -
    f#(T restricted psi)] <= ||boundary(T restricted psi)||(|g - f|
    sigma^(n-1))", Federer 4.3.1, p. 436, by 4.1.14, p. 371.  Direct
    formalisation; the book's hypothesis "T is normal" is used only
    through M(boundary(T restricted psi)) < infinity, which is assumed. *)
Theorem federer_4_3_1_homotopy_mass (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (psi:DT k):
  (@CurrentMass.value R h2 N j U hU (bd (contract psi T))< +oo)%E->
  @is_integration_representable_current R h2 N j U hU (bd (contract psi T))
  /\ forall hRep:@is_integration_representable_current R h2 N j U hU
      (bd (contract psi T)),
    (@CurrentMass.value R h2 n (1+j) Full hFull
      (@map_slice_image R h2 N n k U hU g hGLocal T hT psi-
       @map_slice_image R h2 N n k U hU f hFLocal T hT psi)<=
     measure_lower_integral
       (@NormalisedCurrent.measure R h2 N j U hU (bd (contract psi T)) hRep)
       weight)%E.
Proof.
move=>hFinite.
rewrite federer_4_3_1_homotopy_image.
exact:(@current_lipschitz_affine_chain_mass R h2 N n j U Full hU hFull f g
  hImage hImage hFLocal hGLocal sigma hSigma hFMajorant hGMajorant
  (bd (contract psi T)) (map_slice_boundary_contraction_flat hT psi)
  hFinite (fun _ _ _ _=>I)).
Qed.

(** Source for [map_slice_functional_homotopy_bound]: the estimate
    |[T restricted g^# phi - T restricted f^# phi](psi)| <= M(phi)
    ||boundary(T restricted psi)||(|g - f| sigma^(n-1)), Federer 4.3.1,
    p. 436, the step from the mass estimate to "F_K(T restricted g^#
    phi - T restricted f^# phi) <= ...".  Supporting lemma; M(phi) is
    any bound B of ||phi(y)||, and a is any real upper bound of the
    weighted integral. *)
Lemma map_slice_functional_homotopy_bound (T:C (k+n))
    (hT:@is_flat_current R h2 N (k+n) U hU T) (psi:DT k) (phi:Y->A)
    (B a:R):
  is_map_slice_bounded_baire_form h2 phi->(forall y,AN (phi y)<=B)->
  (@CurrentMass.value R h2 N j U hU (bd (contract psi T))< +oo)%E->
  (forall hRep:@is_integration_representable_current R h2 N j U hU
      (bd (contract psi T)),
    (measure_lower_integral
      (@NormalisedCurrent.measure R h2 N j U hU (bd (contract psi T)) hRep)
      weight<=a%:E)%E)->
  `|@map_slice_functional R h2 N n k U hU g hGLocal T hT phi psi-
    @map_slice_functional R h2 N n k U hU f hFLocal T hT phi psi|<=B*a.
Proof.
move=>hPhi hB hFinite hA.
have[hRep hMass]:=federer_4_3_1_homotopy_mass hT hFinite.
have hQf:=@map_slice_image_flat R h2 N n k U hU f hFLocal T hT psi.
have hQg:=@map_slice_image_flat R h2 N n k U hU g hGLocal T hT psi.
pose Qf:=@map_slice_image R h2 N n k U hU f hFLocal T hT psi.
pose Qg:=@map_slice_image R h2 N n k U hU g hGLocal T hT psi.
have hDiff:Qg-Qf=(-1)*:Qf+Qg by rewrite scaleN1r addrC.
have hDiffFlat:@is_flat_current R h2 n n Full hFull (Qg-Qf).
  rewrite hDiff.
  exact:(@flat_current_linear_combination R h2 n n Full hFull (-1) Qf Qg
    hQf hQg).
have hB0:0<=B:=le_trans (real_seminorm_nonnegative
  (@current_form_comass_real_norm R h2 n n).1 (phi 0)) (hB 0).
have[w [_ [hw hBound]]]:=@map_slice_top_action_bound R h2 n (Qg-Qf) phi B
  hDiffFlat hPhi.1 hB0 hB.
have hTop:map_slice_top_action (Qg-Qf) phi=
    map_slice_top_action Qg phi-map_slice_top_action Qf phi.
  rewrite hDiff (map_slice_top_action_linear (-1) hPhi hQf hQg).
  by rewrite mulN1r addrC.
rewrite /map_slice_functional -/Qf -/Qg -mulrBr normrM normrX normrN1.
rewrite expr1n mul1r -hTop.
apply:(le_trans hBound);apply:ler_wpM2l;first exact:hB0.
have hM:=le_trans (hMass hRep) (hA hRep).
by rewrite hw lee_fin in hM.
Qed.
End MapSliceHomotopy.
