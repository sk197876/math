(** Federer (1969), 4.1.32, p. 393: the
    deformation chain is linear on the finite
    alternating face sum. When the target is
    full Euclidean space, the original independent
    affine-chain law computes every value on the
    common original source and all real times.
    Use the existing product and flat-image linearity;
    no affine chain is reconstructed.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom ModuleQuotient SubspaceCarrier
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct LipschitzUP CurrentSpaces
  CurrentSupportGeometry CurrentOpenRestriction CurrentCartesianDomain
  CurrentCartesianProductSealed CurrentCartesianProductBilinear
  CurrentHomotopyUP CurrentHomotopyDomain CurrentHomotopyTimeSegment
  CurrentAffineHomotopySealed CurrentLipschitzAffineChainUP
  CurrentLipschitzAffineChainSealed CurrentLipschitzAffineChainBasic
  CurrentAffineNeighbourhoodProductFlat FlatCurrentsUP FlatCurrentUnion
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatPushforwardZero.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section CurrentAffineChainFullTargetLinear.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu m:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>@norm_full_domain_interior R Y NY y).
Variables f g:X->Y.
Hypotheses (hFLocal:@is_locally_metric_lipschitz R
    (real_norm_metric_space hNX) (real_norm_metric_space hNY) U f)
  (hGLocal:@is_locally_metric_lipschitz R
    (real_norm_metric_space hNX) (real_norm_metric_space hNY) U g).
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation D:=(@current_space R h2 nu Full hFull (1+m)%N).
Local Notation Flat:=(@is_flat_current R h2 n m U hU).
Local Notation Chain:=(fun (T:C) (hT:Flat T)=>
  @CurrentLipschitzAffineChain.value R h2 n nu m U Full hU hFull f g
    hFLocal hGLocal T hT (fun t x ht hx=>I)).
Local Notation Time:=(fun _:R=>True).

(** Source for [all_time_interval]: all real times form
    an admissible open parameter interval of 4.1.9,
    p. 363, for the full-target affine deformation
    used in 4.1.32, p. 393. *)
Local Definition all_time_interval:@is_homotopy_parameter_interval R Time.
Proof. constructor;[exact:openT|by move=>s t u hs ht hBetween|exact:I|exact:I]. Defined.
Local Notation AT:=(@current_homotopy_time_domain R Time).
Local Notation hAT:=(@current_homotopy_time_domain_open R Time all_time_interval).
Local Notation AU:=(@current_homotopy_product_domain R n Time U).
Local Notation hAU:=(@current_cartesian_domain_open R 1%N n AT U hAT hU).
Local Notation Inclusion:=(fun x (hx:U x)=>hx).
Local Notation Product:=(fun T:C=>@current_affine_neighbourhood_product R h2 n m
  Time all_time_interval U U hU hU Inclusion T).
Local Notation ProductFlat:=(fun (T:C) (hT:Flat T)=>
  @current_affine_neighbourhood_product_flat R h2 n m Time all_time_interval
    U U hU hU Inclusion T hT (fun x hx=>hx.1)).
Local Notation H:=(@CurrentAffineHomotopy.value R n nu f g).
Local Notation hHImage:=(@current_affine_neighbourhood_image R n nu
  Time U Full f g (fun t x ht hx=>I)).
Local Notation hHLocal:=(@current_affine_neighbourhood_local R n nu U U
  hU Inclusion f g hFLocal hGLocal Time all_time_interval).
Local Notation Push:=(@CurrentFlatLipschitzPushforward.value R h2 (1+n)%N nu
  (1+m)%N AU Full hAU hFull H hHImage hHLocal).

(** Source for [full_affine_chain_value]: the original
    neighbourhood law of 4.1.14, pp. 371–372,
    computes the affine chain on its original U
    when the target is full, supporting 4.1.32,
    p. 393. *)
Local Lemma full_affine_chain_value (T:C) (hT:Flat T):
  Chain T hT=Push (Product T) (ProductFlat T hT).
Proof.
exact:(@CurrentLipschitzAffineChain.laws R h2 n nu m U Full hU hFull
  f g hFLocal hGLocal T hT (fun t x ht hx=>I)).2
  Time all_time_interval U hU Inclusion (fun x hx=>hx.1)
  (fun t x ht hx=>I) (ProductFlat T hT).
Qed.

(** Source for [current_affine_chain_full_congruence]:
    equal original flat sources give equal affine
    deformation chains in full Euclidean target space,
    supporting Federer 4.1.32, p. 393. *)
Theorem current_affine_chain_full_congruence (T S:C) (hT:Flat T) (hS:Flat S):
  T=S->Chain T hT=Chain S hS.
Proof.
move=>hEquality;subst S.
exact:(@current_lipschitz_affine_chain_proof_independent R h2 n nu m U Full
  hU hFull f g hFLocal hGLocal T hT hS
  (fun t x ht hx=>I) (fun t x ht hx=>I)).
Qed.

(** Source for [current_affine_chain_full_linear]:
    the original affine deformation operator is linear
    on flat compact sources, used in the boundary
    induction of Federer 4.1.32, p. 393. *)
Theorem current_affine_chain_full_linear c (T S:C)
    (hT:Flat T) (hS:Flat S) (hSum:Flat (c*:T+S)):
  Chain (c*:T+S) hSum=c*:Chain T hT+Chain S hS.
Proof.
apply: (eq_trans (@full_affine_chain_value (c*:T+S) hSum)).
have hProduct:Product (c*:T+S)=c*:Product T+Product S.
  rewrite /current_affine_neighbourhood_product
    (linearP (@current_open_restriction R h2 n m U U hU hU Inclusion)).
  exact:current_cartesian_product_second_linear.
pose hCombination:=@flat_current_linear_combination R h2 (1+n)%N (1+m)%N
  AU hAU c (Product T) (Product S) (ProductFlat T hT) (ProductFlat S hS).
have hCompare:=@current_flat_lipschitz_pushforward_congruence R h2 (1+n)%N nu
  (1+m)%N AU Full hAU hFull H hHImage hHLocal
  (Product (c*:T+S)) (c*:Product T+Product S) (ProductFlat (c*:T+S) hSum)
  hCombination hProduct.
apply: (eq_trans hCompare).
have hLinear := @current_flat_lipschitz_pushforward_linear R h2 (1+n)%N nu
  (1+m)%N AU Full hAU hFull H hHImage hHLocal c (Product T) (Product S)
  (ProductFlat T hT) (ProductFlat S hS).
apply: (eq_trans hLinear).
exact (congr2 (fun u v:D=>c*:u+v)
  (esym (@full_affine_chain_value T hT)) (esym (@full_affine_chain_value S hS))).
Qed.

(** Source for [current_affine_chain_full_zero]: the
    zero source has zero original affine deformation
    chain, supporting degenerate simplexes in the proof
    of 4.1.32, p. 393. *)
Theorem current_affine_chain_full_zero (hZero:Flat (0:C)):
  Chain 0 hZero=0.
Proof.
have hLinear:=@current_affine_chain_full_linear 1 (0:C) 0 hZero hZero
  (@flat_current_linear_combination R h2 n m U hU 1 0 0 hZero hZero).
have hInput:1*:(0:C)+0=0 by rewrite scaler0 addr0.
have hCompare:=current_affine_chain_full_congruence
  (@flat_current_linear_combination R h2 n m U hU 1 0 0 hZero hZero)
  hZero hInput.
rewrite hCompare scale1r in hLinear.
have hCancel:=congr1 (fun C=>C-Chain 0 hZero) hLinear.
by rewrite subrr addrK in hCancel.
Qed.

Local Notation FS:=(@flat_current_union_subspace R h2 n m U hU).
Local Notation FC:=(@subspace_space R C FS).
Local Notation inc:=(@subspace_inclusion R C FS).
(** Source for [full_affine_chain_hom]: package the
    preceding actual affine-chain linearity on the
    original flat union, supporting the face sum
    in 4.1.32, p. 393. *)
Local Definition full_affine_chain_hom:Hom FC D.
Proof.
refine (@HomMap R FC D (fun z=>Chain (inc z) (subspace_valP z)) _).
apply/asboolP=>c z w.
have hImageSum : inc (c*:z+w) = c*:inc z+inc w by rewrite linearD linearZ.
pose hFlatSum := @flat_current_linear_combination R h2 n m U hU c (inc z) (inc w)
  (subspace_valP z) (subspace_valP w).
exact (eq_trans
  (@current_affine_chain_full_congruence (inc (c*:z+w)) (c*:inc z+inc w)
    (subspace_valP (c*:z+w)) hFlatSum hImageSum)
  (@current_affine_chain_full_linear c (inc z) (inc w)
    (subspace_valP z) (subspace_valP w) hFlatSum)).
Defined.

(** Source for [current_affine_chain_full_weighted_sum]:
    the actual affine chain respects the literal
    finite alternating face sum in 4.1.32,
    p. 393. The empty family and every
    source flatness witness are allowed. *)
Theorem current_affine_chain_full_weighted_sum q (a:'I_q->R) (T:'I_q->C)
    (hT:forall i,Flat (T i)) (hSum:Flat (\sum_i a i*:T i)):
  Chain (\sum_i a i*:T i) hSum=\sum_i a i*:Chain (T i) (hT i).
Proof.
pose t:'I_q->FC:=fun i=>@subspace_lift R C FS (T i) (hT i).
pose z:FC:=\sum_i a i*:t i.
have hValue:inc z=\sum_i a i*:T i.
  rewrite /z linear_sum;apply:eq_bigr=>i _;exact:linearZ.
have hCompare:=@current_affine_chain_full_congruence (inc z) (\sum_i a i*:T i)
  (subspace_valP z) hSum hValue.
apply: (eq_trans (esym hCompare)).
change (full_affine_chain_hom z=\sum_i a i*:Chain (T i) (hT i)).
rewrite -(hom_as_linearE full_affine_chain_hom z) /z linear_sum.
apply:eq_bigr=>i _; rewrite linearZ hom_as_linearE.
have hTerm:=@current_affine_chain_full_congruence (inc (t i)) (T i)
  (subspace_valP (t i)) (hT i) (erefl _).
exact (congr1 (fun s:D=>a i*:s) hTerm).
Qed.
End CurrentAffineChainFullTargetLinear.
