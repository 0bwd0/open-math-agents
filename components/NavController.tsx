"use client";

import { useEffect } from "react";
import { usePathname } from "next/navigation";

export default function NavController() {
  const pathname = usePathname();
  useEffect(() => {
    const nav = document.querySelector<HTMLElement>("nav.nav");
    const dropdown = nav?.querySelector<HTMLDetailsElement>("details.drop");
    if (!nav || !dropdown) return;
    dropdown.open = false;
    const links = [...nav.querySelectorAll<HTMLAnchorElement>("a[href^='/']")];
    const current = links.filter((link) => pathname === link.pathname || pathname.startsWith(link.pathname + "/"))
      .sort((a, b) => b.pathname.length - a.pathname.length)[0];
    for (const link of links) {
      if (link.pathname === current?.pathname) link.setAttribute("aria-current", "page");
      else link.removeAttribute("aria-current");
    }
    const onClick = ({ target }: MouseEvent) => {
      if (target instanceof Element && (!dropdown.contains(target) || target.closest("a"))) dropdown.open = false;
    };
    const onKey = ({ key }: KeyboardEvent) => {
      if (key !== "Escape" || !dropdown.open) return;
      dropdown.open = false;
      dropdown.querySelector("summary")?.focus();
    };
    document.addEventListener("click", onClick);
    document.addEventListener("keydown", onKey);
    return () => {
      document.removeEventListener("click", onClick);
      document.removeEventListener("keydown", onKey);
    };
  }, [pathname]);
  return null;
}
