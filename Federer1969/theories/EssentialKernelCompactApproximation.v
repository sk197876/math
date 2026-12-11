(** Federer (1969), 5.2.7, p. 542, comparison with 4.1.2:
    compact smooth approximations to the original singular kernel. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormDifferentialUP NormRegularity
  AnnularCutoffUP AnnularCutoffScaling EssentialKernelCutoffSmooth
  EssentialKernelCutoffDifferential EssentialKernelOuterCutoff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelApproximation.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation punctured := (fun x:X=>is_true (x!=0)).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Variables (K:X->V) (D:X->Hom X V).
Variables (t C s:R) (u:X->R^o).

(** Source for [essential_kernel_compact_approximation]: Federer
    5.2.7, p. 542, the smooth comparison in the kernel differentiation
    argument. One fixed exterior support suffices on the prescribed ball.
    Only the scaled inner radius changes. Both the kernel and its first
    differential agree exactly beyond that inner radius on the ball. *)
Theorem essential_kernel_compact_approximation r :
  0<t -> 0<s -> 0<r -> is_norm_annular_cutoff hN t u C ->
  norm_class_all_orders hN hNV punctured K ->
  (forall x, punctured x -> has_norm_differential N NV punctured K x (D x)) ->
  exists (F:X->V) (E:X->Hom X V),
    norm_class_all_orders hN hNV setT F /\
    (forall x, has_norm_differential N NV setT F x (E x)) /\
    (forall x, (s+1)/t<N x -> F x=0 /\ E x=0) /\
    (forall x, N x<s -> r<N x -> F x=K x /\ E x=D x) /\
    (forall x, N x<s -> NV (F x-K x)<=NV (K x)) /\
    forall x v, N x<s ->
      NV ((E x-D x) v)<=NV (D x v)+((C/r)*N v)*NV (K x).
Proof.
move=>ht hs hr hU hK hD.
have hC := annular_cutoff_bound_positive hU.
have [w hw] := @scaled_annular_cutoff_exists R X N hN t u C 0 r hU hr.
have hSmooth := @essential_kernel_cutoff_smooth R m V NV hNV K w t r C ht hr hw hK.
have [A [hA [hEqual hErr]]] := @essential_kernel_cutoff_differential_error R m V NV hNV
  K D w t r C ht hr (ltW hC) hw hK hD.
pose rho := (s+1)/t.
have hRho : 0<rho by rewrite /rho divr_gt0 //; lra.
have hPlateau : t*rho=s+1 by rewrite /rho mulrC divfK ?gt_eqF.
have [phi hPhi] := @scaled_annular_cutoff_exists R X N hN t u C 0 rho hU hRho.
have [hF [hFOff [E [hE [hEOff hOn]]]]] :=
  @essential_kernel_outer_cutoff R m V NV hNV (fun x=>(1-w x)*:K x) A phi t rho C
    hPhi hSmooth hA.
exists (fun x=>phi x*:((1-w x)*:K x)), E; split; first exact hF.
split; first exact hE.
split; first by move=>x hx; split; [exact: hFOff x hx|exact: hEOff x hx].
have hExact x : N x<s -> phi x*:((1-w x)*:K x)=(1-w x)*:K x /\ E x=A x.
  move=>hx; apply: hOn; rewrite hPlateau; lra.
split.
- move=>x hx hxR; have [hFx hEx] := hExact x hx.
  rewrite hFx hEx (hEqual x hxR).
  split; last reflexivity.
  exact: (@essential_kernel_cutoff_outside R m V K w t r C hw x (ltW hxR)).
- split.
  + move=>x hx; have [hFx _] := hExact x hx; rewrite hFx.
    exact: (@essential_kernel_cutoff_value_error R m V NV hNV K w t r C hw x).
  + move=>x v hx; have [_ hEx] := hExact x hx; rewrite hEx.
    exact: hErr.
Qed.
End KernelApproximation.
