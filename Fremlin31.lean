module

import Mathlib

variable {α : Type*} [BooleanRing α]

lemma L331C1 (a:α):a^2=a:=by
  rw[BooleanRing.toRing.npow_succ]
  rw[BooleanRing.toRing.npow_succ]
  rw[BooleanRing.toRing.npow_zero]
  rw[BooleanRing.toRing.one_mul]
  rw[BooleanRing.mul_self]

lemma L331C2 (a:α):a+a=a*4:=by
  rw[← BooleanRing.mul_self (a+a)]
  ring
  rw[L331C1]

lemma L331C3 (a:α):a*4=a+a+a+a:=by
  ring

lemma L331C4 (a:α):a*2=a+a:=by
  ring

theorem T331C1 (a: α):a+a=0:= by
  have h:a+a=a*4:=L331C2 a
  rw[L331C3] at h
  have h':=congr_arg (fun x=>-(a+a)+x) h
  ring_nf at h'
  rw[L331C4] at h'
  exact h'.symm

lemma L331C5 (a:α):2*a=a+a:=by
  ring
